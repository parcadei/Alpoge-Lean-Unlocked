import P.MatrixCompatibilityComp_M30299
import P.AffineLieMorphism_M43739

open int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Module
noncomputable section
namespace finite_place_sum.ControlledFiberMap

variable {K M L : Equ_100} [NumberField K] [NumberField M] [NumberField L] {A : Abe_100 K} {e : Alg_100 →+* ℂ}
  {ε : ℚ → Alg_100} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type (Fin g)}
omit [NumberField K] [NumberField M]

theorem TorsionUniformization_1.bounded_doubled_coordinates (h : TorsionUniformization_1 A X π) (analytic_at_of_local_condition : l ≠ 0) (k : ∀ a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _, π (l • a) = 0) :
    PeriodIsogenyData X π X.Ω (fun _ : Unit => .id) l :=
  ⟨h, X.dyadic_quadratic_valuation_bound.sg, ⟨fun _ => linear_substitution_identity, by simp, analytic_at_of_local_condition, fun _ _ q => nsmul_mem q _⟩,
    fun x => ⟨x (), fun _ => rfl⟩, fun _ q => h.ker.1 (q ()), fun a q _ => k a q⟩

theorem TorsionUniformization_1.affine_lie_morphism_of_torsion_fixed (h : TorsionUniformization_1 A X π) (analytic_at_of_local_condition : l ≠ 0) (k : ∀ a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _, π (l • a) = 0) {γ : compatible_group_actions K}
    (r : γ.1 (ε (1 / 8)) = ε (1 / 8)) (f : ∀ P : PairedCoreHypotheses.TranslatedThresholdFamily A, (8 * l) • P = 0 → γ • P = P) :
    AffineLieMorphism ε π (fun _ : Unit => .id) γ := by
  refine ⟨⟨fun P q => f P (by rw [mul_comm, mul_smul, q, smul_zero]), r⟩, 8 * l, by positivity,
    fun N U ⟨d, hd⟩ u => ⟨U, fun _ _ => rfl, fun a q => h.ker.1 ?_⟩⟩
  have : (8 * l) • π a = 0 := by rw [← map_nsmul, mul_comm, mul_smul, k _ q]
  rw [AddMonoidHom.mem_ker, map_sub, ← (u a (by
    rw [map_nsmul, hd, mul_comm, mul_smul, this, smul_zero])).1, f _ this, sub_self]

end finite_place_sum.ControlledFiberMap

end
