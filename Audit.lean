module
import ClosedForm
open scoped RealInnerProductSpace
#print axioms ClosedForm.GraphEnergy
#print axioms ClosedForm.GraphEnergy.form
#print axioms ClosedForm.GraphEnergy.form_eq
#print axioms ClosedForm.GraphEnergy.coercive
#print axioms ClosedForm.GraphEnergy.solve
#print axioms ClosedForm.GraphEnergy.weak
#print axioms ClosedForm.GraphEnergy.unique
#print axioms ClosedForm.GraphEnergy.variational
#print axioms ClosedForm.MassGraph.Model
#print axioms ClosedForm.MassGraph.kinetic
#print axioms ClosedForm.MassGraph.graph
#print axioms ClosedForm.MassGraph.positive
#print axioms ClosedForm.MassGraph.symmetric
#print axioms ClosedForm.MassGraph.accretive
#print axioms ClosedForm.MassGraph.shift
#print axioms ClosedForm.MassGraph.shifted
#print axioms ClosedForm.MassGraph.R
#print axioms ClosedForm.MassGraph.inverse
#print axioms ClosedForm.MassGraph.full
#print axioms ClosedForm.MassGraph.adjoint
#print axioms ClosedForm.MassGraph.functional
#print axioms ClosedForm.MassFamily.twoShiftInverse
#print axioms ClosedForm.MassFamily.familyBound
#print axioms ClosedForm.MassFamily.symmetry
#print axioms ClosedForm.MassFamily.linear
#print axioms ClosedForm.MassFamily.op
#print axioms ClosedForm.MassFamily.identity
#print axioms ClosedForm.MassFamily.dense
#print axioms ClosedForm.AbelForm.K
#print axioms ClosedForm.AbelForm.K_eq
#print axioms ClosedForm.AbelForm.K_sym
#print axioms ClosedForm.AbelForm.K_pos
#print axioms ClosedForm.AbelForm.rate
#print axioms ClosedForm.AbelForm.rate_one
#print axioms ClosedForm.AbelForm.rate_mono
#print axioms ClosedForm.AbelForm.rate_pos
#print axioms ClosedForm.AbelForm.approx
#print axioms ClosedForm.AbelForm.cost
#print axioms ClosedForm.AbelForm.approx_weak
#print axioms ClosedForm.AbelForm.loss_gap
#print axioms ClosedForm.AbelForm.minimizes
#print axioms ClosedForm.AbelForm.best
#print axioms ClosedForm.AbelForm.best_mono
#print axioms ClosedForm.AbelForm.best_bound
#print axioms ClosedForm.AbelForm.gap_bound
#print axioms ClosedForm.AbelForm.approx_limit
#print axioms ClosedForm.AbelForm.abel
#print axioms ClosedForm.DualCurrent.A
#print axioms ClosedForm.DualCurrent.A_eq
#print axioms ClosedForm.DualCurrent.sym
#print axioms ClosedForm.DualCurrent.nonneg
#print axioms ClosedForm.DualCurrent.withLoad
#print axioms ClosedForm.DualCurrent.withLoad_eq
#print axioms ClosedForm.DualCurrent.dual
#print axioms ClosedForm.DualCurrent.dual_weak
#print axioms ClosedForm.DualCurrent.reg
#print axioms ClosedForm.DualCurrent.approx_shifted
#print axioms ClosedForm.DualCurrent.reg_pair
#print axioms ClosedForm.DualCurrent.reg_pair_limit
#print axioms ClosedForm.DualCurrent.mass_bound
#print axioms ClosedForm.DualCurrent.energy_bound
#print axioms ClosedForm.DualCurrent.variational
#print axioms ClosedForm.DualCurrent.back
#print axioms ClosedForm.DualCurrent.back_weak
#print axioms ClosedForm.DualCurrent.energy
#print axioms ClosedForm.DualCurrent.regEnergy
#print axioms ClosedForm.DualCurrent.regEnergy_eq
#print axioms ClosedForm.DualCurrent.energy_upper
#print axioms ClosedForm.DualCurrent.energy_lower
#print axioms ClosedForm.DualCurrent.energy_limit
#print axioms ClosedForm.PositiveShift

example {V H Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  (a : ClosedForm.MassGraph.Model V H Y) {q z : ℝ} (hq : 0 < q) (hz : 0 < z)
  (hinj : Function.Injective a.M) (ℓ : V →L[ℝ] ℝ) :
  Filter.Tendsto (ClosedForm.DualCurrent.regEnergy a q hz ℓ) Filter.atTop
    (nhds (ClosedForm.DualCurrent.energy a q hz ℓ)) :=
  ClosedForm.DualCurrent.energy_limit a hq hz hinj ℓ

