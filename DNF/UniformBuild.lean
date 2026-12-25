import DNF.UniformIndex

/-! Generate a serialized chip directly. In particular, combining two
expressions just joins their instruction trees. The execution proof
charges the full expansion, even for common subexpressions. -/
namespace DNF.Uniform
open Hardware Emit Numbered Restriction
variable {X Y : Domain} {w n : X → ℕ} {a b c : X → Code}
  {I : X → Type} [∀ x, Numbered (I x)] {v u : ∀ x, I x → Code}

def binaryCode (w : ℕ) (a : Code) := image (compile w a)
def Build (X : Domain) (w : X → ℕ) (a : X → Code) :=
  Fast X (fun x => binaryCode (w x) (a x))

def Series (X : Domain) (w : X → ℕ) {I : X → Type} [∀ x, Numbered (I x)]
    (v : ∀ x, I x → Code) : Prop :=
  ∀ ⦃Y⦄ (r : Map Y X) (i : ∀ y, I (r y)), Idx Y i →
    Build Y (fun y => w (r y)) (fun y => v (r y) (i y))

theorem Series.onMap (h : Series X w v) (r : Map Y X) :
    Series Y (fun y => w (r y)) (fun y => v (r y)) :=
  fun ⦃_⦄ s => h (r.comp s)
theorem Series.atIndex (h : Series X w v) {i : ∀ x, I x} (g : Idx X i) :
    Build X w (fun x => v x (i x)) := h (Map.id X) i g

private theorem slotGen (h : Count X n) : Generates X (fun x => slot (n x)) := by
  apply Generates.loop h (fun _ => slot) (.const _)
  intro Y r j _ prev; simp only [slot]; exact (Generates.const _).pipe prev

namespace Build
theorem gen (h : Build X w a) : Generates X (fun x => compile (w x) (a x)) := h
theorem onMap (h : Build X w a) (r : Map Y X) :
    Build Y (fun y => w (r y)) (fun y => a (r y)) := Fast.onMap h r
theorem eq (h : Build X w a) (e : ∀ x, a x = b x) : Build X w b := funext e ▸ h
theorem num (h : Num X n) : Build X w (fun x => .num (n x)) := by
  have l : Generates X (fun x => Chip.lit (X := regs) (n x)) :=
    (Fast.const _).pair h.code
  simp only [Build,binaryCode,compile]
  exact l.fork (.const (Chip.fork (.lit 0) (.lit 1)))
theorem lit (i : ℕ) : Build X w (fun _ => .num i) := num (.const i)
theorem flag {v : X → Bool} (h : Idx X v) : Build X w (fun x => Emit.flag (v x)) :=
  num h.bool.asNum.big
theorem load {i : ∀ x, I x} (b : Emit.Bank) (h : Idx X i) (s : Len X I) :
    Build X w (fun x => Emit.load b (i x)) := by
  simp only [Build,binaryCode,Emit.load,compile]
  exact (Generates.const (bank b)).pipe (slotGen (h.small s))
theorem gate (h : Build X w a) (hw : Count X w) (o : Arithmetic.Op) (g : Build X w b) :
    Build X w (fun x => .gate o (a x) (b x)) := by
  simp only [Build,binaryCode,compile]
  exact (h.gen.fork g.gen).pipe (hw.alu o)
theorem unary (h : Build X w a) (hw : Count X w) (o : Arithmetic.Op) :
    Build X w (fun x => Emit.unary o (a x)) := h.gate hw o (.lit 0)
theorem neg (h : Build X w a) (hw : Count X w) : Build X w (fun x => Emit.neg (a x)) :=
  (lit 1).gate hw .sub h
theorem mux (h : Build X w a) (hw : Count X w) (g : Build X w b) (k : Build X w c) :
    Build X w (fun x => .mux (a x) (b x) (c x)) := by
  simp only [Build,binaryCode,compile]
  exact ((h.gen.pipe hw.oneGen).fork (g.gen.fork k.gen)).pipe hw.chooseGen
theorem ite {p : X → Prop} [∀ x, Decidable (p x)] (t : Test X p)
    (h : Build X w a) (g : Build X w b) :
    Build X w (fun x => if p x then a x else b x) :=
  (t.cond h g).eq fun _ => by dsimp only; split <;> rfl

private theorem fold {P : Port} (s : Len X I) (g : Series X w v)
    (f : X → Expression → Chip regs P → Chip regs P) (z : Chip regs P)
    (t : ∀ {Y} (r : Map Y X) {a : Y → Expression} {b : Y → Chip regs P},
      Generates Y a → Generates Y b → Generates Y (fun y => f (r y) (a y) (b y))) :
    Generates X (fun x => ((row (v x)).map (compile (w x))).foldr (f x) z) := by
  simp only [row,List.map_ofFn]
  apply Fast.foldr _ s _ _ (fun _ => z) (fun _ => image) (.const _)
  intro Y r i hi u prev
  exact t r (g r _ (.decode hi.big)).gen prev

theorem sum (hw : Count X w) (s : Len X I) (g : Series X w v) :
    Build X w (fun x => Emit.sum (v x)) := by
  simp only [Build,binaryCode,Emit.sum,compile]
  exact fold s g (fun x => binary (w x) .add) (Chip.number 0) fun {_} r {_ _} h k =>
    (h.fork k).pipe ((hw.onMap r).alu .add)
theorem prod (hw : Count X w) (s : Len X I) (g : Series X w v) :
    Build X w (fun x => Emit.prod (v x)) := by
  simp only [Build,binaryCode,Emit.prod,compile]
  exact fold s g (fun x => binary (w x) .mul) (Chip.number 1) fun {_} r {_ _} h k =>
    (h.fork k).pipe ((hw.onMap r).alu .mul)
theorem bind (b : Emit.Bank) (s : Len X I) (g : Series X w v) (h : Build X w a) :
    Build X w (fun x => .bind b (row (v x)) (a x)) := by
  simp only [Build,binaryCode,compile]
  exact ((fold s g (fun _ => appendCell) Chip.empty fun {_} _ {_ _} u t => (u.fork t).pipe (.const _)).fork
    (.const _)).pipe ((Generates.const (setBank b)).pipe h.gen)
theorem any (hw : Count X w) (s : Len X I) (g : Series X w v) :
    Build X w (fun x => someBit (v x)) :=
  (prod (v := fun x i => Emit.neg (v x i)) hw s
    fun ⦃_⦄ r i c => (g r i c).neg (hw.onMap r)).neg hw
theorem pick (hw : Count X w) (s : Len X I) (g : Series X w v) (h : Series X w u) :
    Build X w (fun x => Emit.pick (v x) (u x)) :=
  sum (v := fun x i => both (v x i) (u x i)) hw s
    fun ⦃_⦄ r i c => (g r i c).gate (hw.onMap r) .mul (h r i c)
theorem parity {s t : ∀ x, Fin (n x) → Code}
    (hw : Count X w) (hn : Count X n) (g : Series X w s) (h : Series X w t) :
    Build X w (fun x => Emit.parity (s x) (t x)) := by
  unfold Emit.parity
  apply prod hw hn
  intro Y r i j
  have u := hw.onMap r
  exact ((g r i j).gate u .mul (h r i j)).mux u ((lit _).unary u .neg) (.lit _)
theorem equal {s : ∀ x, Fin (n x) → Code} {t : ∀ x, Word (n x)}
    (hw : Count X w) (hn : Count X n) (g : Series X w s) (h : Idx X t) :
    Build X w (fun x => Emit.equal (s x) (t x)) := by
  unfold Emit.equal
  apply prod hw hn
  intro Y r i j
  exact (g r i j).gate (hw.onMap r) .eq (flag ((h.onMap r).get (Num.const 2)
    (j.index (hn.onMap r))))
end Build

theorem Series.load (b : Emit.Bank) (s : Len X I) :
    Series X w (fun x => @Emit.load (I x) _ b) :=
  fun ⦃_⦄ r _ h => Build.load b h (s.onMap r)
theorem Series.flag {v : ∀ x, Word (n x)} (h : Idx X v) (s : Count X n) :
    Series X w (fun x => Emit.flag ∘ v x) :=
  fun ⦃_⦄ r _ i => Build.flag ((h.onMap r).get (Num.const 2) (i.index (s.onMap r)))
theorem Series.choose (hw : Count X w) (s : Len X I) (g : Series X w v) :
    Series X w (fun x => Emit.choose (v x)) := by
  intro Y r i hi
  unfold Emit.choose
  apply Build.prod (hw.onMap r) (s.onMap r)
  intro Z t j hj
  let u := r.comp t
  have a := (g r i hi).onMap t
  have b := g u j hj
  have w' := hw.onMap u
  exact (Build.ite ((hi.onMap t).val.le hj.val) (a.gate w' .le b)
    (a.gate w' .lt b)).eq fun z => by
      simp only [rank,Map.comp,Fin.le_def]; split <;> rfl
end DNF.Uniform
