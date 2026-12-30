module
public import ClosedForm.GraphEnergy

@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace ClosedForm.MassGraph
set_option maxHeartbeats 600000

open scoped RealInnerProductSpace
variable {V H Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

structure Model (V H Y : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] where
  p : GraphEnergy V Y
  M : V →L[ℝ] H
  dense : DenseRange M
  bound : ∀ v, ‖M v‖^2 ≤ p.B v v

variable (a : Model V H Y) {q z : ℝ}

def kinetic (q : ℝ) (u v : V) := a.p.form q u v - ⟪a.M u,a.M v⟫
def graph (q : ℝ) (x y : H) := ∃ u : V, a.M u = x ∧ ∀ v, kinetic a q u v = ⟪y,a.M v⟫

theorem positive (hq : 0 < q) (u : V) : 0 ≤ kinetic a q u u := by
  rw [kinetic,GraphEnergy.form_eq,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  exact sub_nonneg.mpr ((a.bound u).trans (le_add_of_nonneg_right (by positivity)))

theorem symmetric (q : ℝ) {x y s t : H} (h : graph a q x y) (k : graph a q s t) :
    ⟪y,s⟫ = ⟪x,t⟫ := by
  obtain ⟨u,rfl,hu⟩ := h
  obtain ⟨v,rfl,hv⟩ := k
  rw [real_inner_comm t _,← hu,← hv,kinetic,kinetic,GraphEnergy.form_eq,GraphEnergy.form_eq,
    a.p.sym u v,real_inner_comm (a.M u),real_inner_comm (a.p.J u)]

theorem accretive (hq : 0 < q) {x y : H} (h : graph a q x y) : 0 ≤ ⟪y,x⟫ := by
  obtain ⟨u,rfl,hu⟩ := h
  rw [← hu]
  exact positive a hq u

def shift (hz : 0 < z) (h : H) : GraphEnergy V Y where
  B := a.p.B + (z-1) • (show H →L[ℝ] H →L[ℝ] ℝ from innerSL ℝ).bilinearComp a.M a.M
  J := a.p.J
  load := (innerSL ℝ h).comp a.M
  sym u v := by
    change a.p.B u v + (z-1)*⟪a.M u,a.M v⟫ = a.p.B v u + (z-1)*⟪a.M v,a.M u⟫
    rw [a.p.sym, real_inner_comm]
  nn u := by
    change 0 ≤ a.p.B u u + (z-1)*⟪a.M u,a.M u⟫
    rw [real_inner_self_eq_norm_sq]
    nlinarith [a.bound u, mul_nonneg hz.le (sq_nonneg ‖a.M u‖)]
  graph := by
    obtain ⟨c,hc,he⟩ := a.p.graph
    refine ⟨min 1 z*c,mul_pos (lt_min one_pos hz) hc,fun u => ?_⟩
    change _ ≤ a.p.B u u + (z-1)*⟪a.M u,a.M u⟫ + ‖a.p.J u‖^2
    rw [real_inner_self_eq_norm_sq,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (he u) (le_min zero_le_one hz.le)).trans ?_
    rcases le_total 1 z with hv|hv
    · rw [min_eq_left hv]
      nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg ‖a.M u‖)]
    · rw [min_eq_right hv]
      nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr (a.bound u)),
        mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg ‖a.p.J u‖)]

theorem shifted (hz : 0 < z) (h : H) (q : ℝ) (u v : V) :
    (shift a hz h).form q u v = kinetic a q u v + z*⟪a.M u,a.M v⟫ := by
  rw [kinetic,GraphEnergy.form_eq,GraphEnergy.form_eq]
  change a.p.B u v + (z-1)*⟪a.M u,a.M v⟫ + q*⟪a.p.J u,a.p.J v⟫ = _
  ring

variable [CompleteSpace V]
def R (hz : 0 < z) (q : ℝ) (h : H) := a.M ((shift a hz h).solve q)

theorem inverse (hz : 0 < z) (hq : 0 < q) (x y : H) :
    graph a q x y ↔ R a hz q (y+z • x) = x := by
  constructor
  · rintro ⟨u,rfl,hu⟩
    apply congrArg a.M
    symm
    apply GraphEnergy.unique _ hq
    intro v
    rw [shifted,hu]
    change _ = ⟪y+z • a.M u,a.M v⟫
    rw [inner_add_left,real_inner_smul_left]
  · intro h
    refine ⟨_,h,fun v => ?_⟩
    have he := (shift a hz (y+z • x)).weak hq v
    rw [shifted] at he
    change kinetic _ _ _ _ + z*⟪R a hz q (y+z • x),a.M v⟫ = ⟪y+z • x,a.M v⟫ at he
    rw [h,inner_add_left,real_inner_smul_left] at he
    exact add_right_cancel he

theorem full (hz : 0 < z) (hq : 0 < q) (h : H) :
    graph a q (R a hz q h) (h - z • R a hz q h) := by
  rw [inverse a hz hq,sub_add_cancel]

theorem adjoint (hq : 0 < q) (x y : H) :
    graph a q x y ↔ ∀ s t, graph a q s t → ⟪y,s⟫ = ⟪x,t⟫ := by
  refine ⟨fun h _ _ k => symmetric a q h k,fun hh => ?_⟩
  let u := R a one_pos q (y+x)
  have hu : graph a q u (y+x-u) := by simpa [u] using full a one_pos hq (y+x)
  have hd (h : H) : ⟪u-x,h⟫ = 0 := by
    let v := R a one_pos q h
    have hv : graph a q v (h-v) := by simpa [v] using full a one_pos hq h
    have e := symmetric a q hu hv
    have e' := hh _ _ hv
    rw [inner_sub_left,inner_add_left,inner_sub_right] at e
    rw [inner_sub_right] at e'
    rw [inner_sub_left]
    linarith
  rw [inverse a one_pos hq,one_smul]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hd (u-x)))

theorem functional (hq : 0 < q) {x y t : H} (hy : graph a q x y) (ht : graph a q x t) :
    y = t := by
  have h0 : graph a q 0 (y-t) := by
    rw [adjoint a hq]
    intro s r hr
    rw [inner_sub_left,symmetric a q hy hr,symmetric a q ht hr,sub_self,inner_zero_left]
  obtain ⟨u,hu,he⟩ := h0
  have hh : (shift a one_pos (0:H)).form q u u = 0 := by
    rw [shifted,he,hu,inner_zero_right,inner_zero_left,mul_zero,add_zero]
  obtain ⟨c,hc,hb⟩ := (shift a one_pos (0:H)).coercive hq
  have hz := hb u
  rw [hh] at hz
  have h : u = 0 := by
    by_contra h
    exact (not_lt.mpr hz) (mul_pos (mul_pos hc (norm_pos_iff.mpr h)) (norm_pos_iff.mpr h))
  subst u
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜:=ℝ)).mp
  apply a.dense.induction_on (p:=fun v => ⟪y-t,v⟫ = 0) (y-t) (isClosed_eq (by fun_prop) continuous_const)
  intro v
  rw [← he]
  simp [kinetic]

end ClosedForm.MassGraph
end

