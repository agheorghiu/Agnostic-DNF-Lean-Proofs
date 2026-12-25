import DNF.UniformDigits

/-! Uniform construction of all the scalar circuits, including those
used to compute the public parameters of the learner itself. -/
namespace DNF.Uniform
open Hardware Chip
variable {X : Domain} {n m : X → ℕ}

namespace Count
theorem multiplier (h : Count X n) (g : Count X m) :
    Generates X (fun x => multiply (n x) (m x)) := by
  apply Generates.loop h (fun x i => multiply i (m x)) (.const _)
  intro Y r j t prev
  simp only [multiply]
  have u := g.onMap r
  exact (((Generates.const _).pipe (prev.pipe (.const _))).fork
    ((Generates.const _).pipe u.selectChip)).pipe (t.succ.add u).adder

theorem finishGen (h : Count X n) : Generates X (fun x => finish (n x)) := by
  have a := h.succ.subtractor
  have z := (Generates.const (@Chip.right .digits Operands)).pipe
    (a.pipe (.const (right ⋙ᶜ invert)))
  exact ((z.fork (.const _)).pipe (.const _)).fork
    ((Generates.const _).pipe (((a.pipe (.const _)).fork
      ((Generates.const _).fork (a.pipe (.const _)))).pipe h.succ.selectChip))

theorem divider (h : Count X n) (g : Count X m) :
    Generates X (fun x => divide (n x) (m x)) := by
  apply Generates.loop h (fun x i => divide i (m x)) (.const _)
  intro Y r j _ prev
  simp only [divide]
  exact (((Generates.const _).pipe prev).fork (.const _)).pipe
    ((Generates.const _).pipe (g.onMap r).finishGen)

theorem zeroGen (h : Count X n) : Generates X (fun x => isZero (n x)) :=
  (Generates.const _).pipe (h.subtractor.pipe (.const _))

theorem stepGen (h : Count X n) : Generates X (fun x => step (n x)) := by
  have a := (Generates.const (@Chip.right .digits .digits)).pipe h.zeroGen
  have b := (a.fork (.const (fork (lit 1) right))).pipe h.selectChip
  exact ((a.fork (.const _)).pipe h.selectChip).fork
    (((Generates.const _).fork b).pipe ((h.divider h).pipe (.const _)))

theorem gcdGen (h : Count X n) (g : Count X m) :
    Generates X (fun x => euclid (n x) (m x)) := by
  apply Generates.loop g (fun x => euclid (n x)) (.const _)
  intro Y r j _ prev
  have a := (h.onMap r).stepGen
  simp only [euclid]
  exact a.pipe (a.pipe prev)

theorem chooseGen (h : Count X n) : Generates X (fun x => Chip.choose (n x)) :=
  ((Generates.const _).pipe h.selectChip).fork
    (((Generates.const _).pipe h.selectChip).fork ((Generates.const _).pipe h.selectChip))

theorem inverseGen (h : Count X n) : Generates X (fun x => inverse (n x)) := by
  have f (i : Chip rat .digits) := (((Generates.const i).pipe h.zeroGen).fork
    (Generates.const (fork (lit (X := rat) 0) den))).pipe h.selectChip
  have a := (Generates.const (fork p negPart)).pipe h.adder
  exact (f p).fork ((f negPart).fork (((a.pipe h.zeroGen).fork
    ((Generates.const _).fork a)).pipe h.selectChip))

theorem normalizeGen (h : Count X n) : Generates X (fun x => normalize (n x)) := by
  have f (i j : Chip rat .digits) :=
    (Generates.const (fork i j)).pipe (h.subtractor.pipe (Generates.const (@left .digits .pin)))
  have a := f p negPart
  have b := f negPart p
  have g := (((a.fork b).pipe h.adder).fork (Generates.const den)).pipe (h.gcdGen h)
  have div {w : X → Chip rat .digits} (z : Generates X w) :=
    (((Generates.const (@left rat .digits)).pipe z).fork (Generates.const (@right rat .digits))).pipe
      ((h.divider h).pipe (Generates.const (@left .digits .digits)))
  exact ((Generates.const _).fork g).pipe ((div a).fork ((div b).fork (div (.const _))))

theorem crossGen (h : Count X n) (i j k l : Chip rat .digits) :
    Generates X (fun x => cross (n x) i j k l) :=
  (((Generates.const _).pipe (h.multiplier h)).fork
    ((Generates.const _).pipe (h.multiplier h))).pipe (h.add h).adder

theorem combineGen (h : Count X n) {a b : X → Chip Pair .digits}
    (u : Generates X a) (v : Generates X b) :
    Generates X (fun x => combine (n x) (a x) (b x)) :=
  (u.fork (v.fork ((Generates.const _).pipe (h.multiplier h)))).pipe
    (h.add h).succ.normalizeGen

theorem sumGen (h : Count X n) : Generates X (fun x => Chip.sum (n x)) :=
  h.combineGen (h.crossGen ..) (h.crossGen ..)
theorem timesGen (h : Count X n) : Generates X (fun x => times (n x)) :=
  h.combineGen (h.crossGen ..) (h.crossGen ..)
theorem posGen (h : Count X n) : Generates X (fun x => positive (n x)) :=
  (Generates.const _).pipe h.zeroGen
theorem leGen (h : Count X n) : Generates X (fun x => Chip.le (n x)) :=
  (Generates.const _).pipe (h.sumGen.pipe (h.add h).succ.posGen)
theorem equalGen (h : Count X n) : Generates X (fun x => equal (n x)) :=
  (h.leGen.fork (((Generates.const _).pipe h.leGen).fork (.const _))).pipe (.const _)
theorem oneGen (h : Count X n) : Generates X (fun x => isOne (n x)) :=
  (Generates.const _).pipe h.equalGen
theorem lowerGen (h : Count X n) : Generates X (fun x => lower (n x)) :=
  (Generates.const _).pipe ((h.leGen.fork (.const _)).pipe h.chooseGen)
theorem upperGen (h : Count X n) : Generates X (fun x => upper (n x)) :=
  (Generates.const _).pipe ((h.leGen.fork (.const _)).pipe h.chooseGen)
theorem alu (h : Count X n) (o : Arithmetic.Op) :
    Generates X (fun x => operation (n x) o) := by
  cases o <;> simp only [operation]
  · exact h.sumGen
  · exact (Generates.const _).pipe h.sumGen
  · exact h.timesGen
  · exact ((Generates.const _).fork ((Generates.const _).pipe h.inverseGen)).pipe h.timesGen
  · exact (Generates.const _).pipe (h.leGen.pipe (.const _))
  · exact h.leGen.pipe (.const _)
  · exact h.equalGen.pipe (.const _)
  · exact (Generates.const _).pipe (h.lowerGen.pipe h.upperGen)
  · exact (Generates.const _).pipe ((h.posGen.fork (.const _)).pipe h.chooseGen)
  · exact (Generates.const _).pipe ((h.posGen.fork (.const _)).pipe h.chooseGen)
  · exact .const _
end Count
end DNF.Uniform
