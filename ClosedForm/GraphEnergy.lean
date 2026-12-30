module
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

/-! Conductance on an energy completion. The reference energy at unit
conductance controls the graph norm. No parameter-indexed family of solutions
is included in the input data. -/

@[expose] public section
open InnerProductSpace
open scoped RealInnerProductSpace
noncomputable section
namespace ClosedForm

structure GraphEnergy (V Y : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] where
  B : V →L[ℝ] V →L[ℝ] ℝ
  J : V →L[ℝ] Y
  load : V →L[ℝ] ℝ
  sym : ∀ u v, B u v = B v u
  nn : ∀ u, 0 ≤ B u u
  graph : ∃ c : ℝ, 0 < c ∧ ∀ u, c * ‖u‖^2 ≤ B u u + ‖J u‖^2

namespace GraphEnergy
variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (p : GraphEnergy V Y)

def form (q : ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  p.B + q • (show Y →L[ℝ] Y →L[ℝ] ℝ from innerSL ℝ).bilinearComp p.J p.J

lemma form_eq (q : ℝ) (u v : V) :
    p.form q u v = p.B u v + q * ⟪p.J u,p.J v⟫ := by
  rfl

theorem coercive {q : ℝ} (hq : 0 < q) : IsCoercive (p.form q) := by
  obtain ⟨c,hc,he⟩ := p.graph
  refine ⟨min 1 q * c, mul_pos (lt_min one_pos hq) hc, ?_⟩
  intro u
  rw [mul_assoc _ ‖u‖, ← sq, mul_assoc, p.form_eq, real_inner_self_eq_norm_sq]
  refine (mul_le_mul_of_nonneg_left (he u) (le_min zero_le_one hq.le)).trans ?_
  rw [mul_add]
  exact add_le_add (by simpa using
    mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) q) (p.nn u))
    (mul_le_mul_of_nonneg_right (min_le_right 1 q) (sq_nonneg _))

variable [CompleteSpace V]

def solve (q : ℝ) : V :=
  if h : 0 < q then
    (p.coercive h).continuousLinearEquivOfBilin.symm ((toDual ℝ V).symm p.load)
  else 0

theorem weak {q : ℝ} (hq : 0 < q) (v : V) :
    p.form q (p.solve q) v = p.load v := by
  rw [← (p.coercive hq).continuousLinearEquivOfBilin_apply, solve, dite_eq_left hq,
      ContinuousLinearEquiv.apply_symm_apply]
  exact toDual_symm_apply

theorem unique {q : ℝ} (hq : 0 < q) {u : V} (hu : ∀ v, p.form q u v = p.load v) :
    u = p.solve q := by
  apply (p.coercive hq).continuousLinearEquivOfBilin.injective
  apply ext_inner_right ℝ
  intro v
  rw [IsCoercive.continuousLinearEquivOfBilin_apply,
      IsCoercive.continuousLinearEquivOfBilin_apply, hu, p.weak hq]

theorem variational {q : ℝ} (hq : 0 < q) :
    IsGreatest (Set.range (fun u => 2 * p.load u - p.form q u u)) (p.load (p.solve q)) := by
  constructor
  · exact ⟨p.solve q, by dsimp only; rw [p.weak hq]; ring⟩
  rintro _ ⟨v,rfl⟩
  have h : 0 ≤ p.form q (p.solve q-v) (p.solve q-v) := by
    rw [p.form_eq, real_inner_self_eq_norm_sq]
    exact add_nonneg (p.nn _) (by positivity)
  have he : p.form q v (p.solve q) = p.form q (p.solve q) v := by
    rw [p.form_eq, p.form_eq, p.sym, real_inner_comm]
  simp only [map_sub] at h
  change 0 ≤ (p.form q (p.solve q) (p.solve q) - p.form q v (p.solve q)) -
    (p.form q (p.solve q) v - p.form q v v) at h
  rw [he, p.weak hq, p.weak hq] at h
  dsimp only
  linarith

end GraphEnergy
end ClosedForm
end
