module
public import P.NumField_Finset_M67439
import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field.NumberFieldResidues
open Ari_102 Ari_102.PrimeLocalAnalysis

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : IntegralBasisPrimeParameters b c)


namespace fraction_generator_specialization_condition

theorem basis_coordinates_mod_sub (q : ℕ) (x y : 𝓞 L) : basis_coordinates_mod b q (x - y) = basis_coordinates_mod b q x - basis_coordinates_mod b q y := by
  simpa [coordinates_eq_basis_mod b] using (coordinate_extension_add_hom b q).map_sub x y

theorem basis_coordinates_mod_eq_iff (q : ℕ) (x y : 𝓞 L) :
    basis_coordinates_mod b q x = basis_coordinates_mod b q y ↔ x - y ∈ Ideal.span {((q : ℕ) : 𝓞 L)} := by
  rw [← coordinates_mod_eq_zero_iff b, basis_coordinates_mod_sub, sub_eq_zero]

theorem lift_add_sub_mem_span (q : ℕ) [NeZero q] (r : mem_of_coordinate_extension D q) (ρ : 𝓞 L) :
    exists_uniform_adjoint_residual_bound b r + ρ - exists_uniform_adjoint_residual_bound b (r + basis_coordinates_mod b q ρ) ∈ Ideal.span {((q : ℕ) : 𝓞 L)} := by
  rw [← coordinates_mod_eq_zero_iff b, basis_coordinates_mod_sub, basis_coordinates_mod_add b, basis_coordinates_mod_lift_1 b, basis_coordinates_mod_lift_1 b, sub_self]

def exists_uniform_arithmetic_bound (b : Module.Basis D ℤ (𝓞 L)) (q : ℕ) [NeZero q] (ρ : 𝓞 L) (r : mem_of_coordinate_extension D q) : 𝓞 L :=
  (Ideal.mem_span_singleton'.1 (lift_add_sub_mem_span (b := b) q r ρ)).choose

theorem coordinate_add_carry (q : ℕ) [NeZero q] (ρ : 𝓞 L) (r : mem_of_coordinate_extension D q) :
    exists_uniform_arithmetic_bound b q ρ r * (q : 𝓞 L) = exists_uniform_adjoint_residual_bound b r + ρ - exists_uniform_adjoint_residual_bound b (r + basis_coordinates_mod b q ρ) :=
  (Ideal.mem_span_singleton'.1 (lift_add_sub_mem_span (b := b) q r ρ)).choose_spec

def split_extension_equiv (ρ ζ : 𝓞 L) : mem_of_coordinate_extension D G.is_conjugate_at_level × mem_of_coordinate_extension D G.B₀ ≃ mem_of_coordinate_extension D G.is_conjugate_at_level × mem_of_coordinate_extension D G.B₀ :=
  Equiv.prodShear (Equiv.addRight (basis_coordinates_mod b G.is_conjugate_at_level ρ))
    fun r => Equiv.addRight (basis_coordinates_mod b G.B₀ (ζ + (G.R' : 𝓞 L) * G.loc_100 * exists_uniform_arithmetic_bound b G.is_conjugate_at_level ρ r))

theorem local_statistic_coordinates (ρ ζ l : 𝓞 L) (p : mem_of_coordinate_extension D G.is_conjugate_at_level × mem_of_coordinate_extension D G.B₀) :
    basis_coordinates_mod b (G.M 0) (l + G.loc_100 * exists_uniform_adjoint_residual_bound b (split_extension_equiv G ρ ζ p).1 + (G.S : 𝓞 L) * exists_uniform_adjoint_residual_bound b (split_extension_equiv G ρ ζ p).2) =
      basis_coordinates_mod b (G.M 0) (l + G.loc_100 * exists_uniform_adjoint_residual_bound b p.1 + (G.S : 𝓞 L) * exists_uniform_adjoint_residual_bound b p.2) +
        basis_coordinates_mod b (G.M 0) (ρ * G.loc_100 + ζ * (G.S : 𝓞 L)) := by
  obtain ⟨r, z⟩ := p
  simp only [split_extension_equiv, Equiv.prodShear_apply, Equiv.coe_addRight]
  set κ := exists_uniform_arithmetic_bound b G.is_conjugate_at_level ρ r
  set w := ζ + (G.R' : 𝓞 L) * G.loc_100 * κ
  have h1 := coordinate_add_carry (b := b) G.is_conjugate_at_level ρ r
  have h2 : exists_uniform_adjoint_residual_bound b (z + basis_coordinates_mod b G.B₀ w) - (exists_uniform_adjoint_residual_bound b z + w) ∈ Ideal.span {((G.B₀ : ℕ) : 𝓞 L)} := by
    rw [← basis_coordinates_mod_eq_iff (b := b), basis_coordinates_mod_lift_1 b, basis_coordinates_mod_add b _ (exists_uniform_adjoint_residual_bound b z) w, basis_coordinates_mod_lift_1 b]
  obtain ⟨μ, hμ⟩ := Ideal.mem_span_singleton'.1 h2
  have hQ : ((G.is_conjugate_at_level : ℕ) : 𝓞 L) = (G.S : 𝓞 L) * (G.R' : 𝓞 L) := by
    simp only [IntegralBasisPrimeParameters.is_conjugate_at_level, IntegralBasisPrimeParameters.S]; push_cast; ring
  have hM : ((G.M 0 : ℕ) : 𝓞 L) = (G.S : 𝓞 L) * (G.B₀ : 𝓞 L) := by
    simp only [IntegralBasisPrimeParameters.M, IntegralBasisPrimeParameters.S, Nat.sub_zero]; push_cast; ring
  rw [hQ] at h1
  rw [← basis_coordinates_mod_add b, basis_coordinates_mod_eq_iff (b := b), Ideal.mem_span_singleton']
  refine ⟨μ, ?_⟩
  rw [hM]
  linear_combination (G.S : 𝓞 L) * hμ - G.loc_100 * h1

end fraction_generator_specialization_condition

open fraction_generator_specialization_condition in
theorem top_coordinate_event_eq {t : Fin G.N → 𝓞 L} (ht : ∀ j, t j ∈ Ideal.span {G.loc_100, (G.S : 𝓞 L)})
    (S' : Set (Fin G.N → mem_of_coordinate_extension D (G.M 0))) :
    thi_100 (fun ω => (fun j : Fin G.N => top G j ω) ∈ S') =
      thi_100 (fun ω => (fun j : Fin G.N => top G j ω + basis_coordinates_mod b (G.M 0) (t j)) ∈ S') := by
  classical
  choose ρ ζ h_le_414 using fun j => Ideal.mem_span_pair.1 (ht j)
  let Y := fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω,
    fun j : Fin G.N => (G.admissible_parameter_pair j ω, G.hypersurface_coefficient_family j ω))
  let Φ := (Equiv.refl ((k : Fin G.n) → mem_of_coordinate_extension D (G.MonotoneOrbitBounds k))).prodCongr
    ((Equiv.refl (mem_of_coordinate_extension D G.B₀)).prodCongr ((Equiv.refl (mem_of_coordinate_extension D G.is_conjugate_at_level)).prodCongr
      (Equiv.piCongrRight fun j : Fin G.N => split_extension_equiv G (ρ j) (ζ j))))
  let F : ((k : Fin G.n) → mem_of_coordinate_extension D (G.MonotoneOrbitBounds k)) × mem_of_coordinate_extension D G.B₀ × mem_of_coordinate_extension D G.is_conjugate_at_level ×
      (Fin G.N → mem_of_coordinate_extension D G.is_conjugate_at_level × mem_of_coordinate_extension D G.B₀) → Fin G.N → mem_of_coordinate_extension D (G.M 0) := fun y j =>
    basis_coordinates_mod b (G.M 0) ((∑ k : Fin G.n, (G.s : 𝓞 L) ^ (k : ℕ) * exists_uniform_adjoint_residual_bound b (y.1 k)) +
      G.loc_100 * exists_uniform_adjoint_residual_bound b (y.2.2.2 j).1 + (G.S : 𝓞 L) * exists_uniform_adjoint_residual_bound b (y.2.2.2 j).2)
  have hF : ∀ ω, (fun j : Fin G.N => top G j ω) = F (Y ω) := by
    intro ω; funext j
    simp only [top, lam, F, Y, Finset.sum_range]
  have h_loc_15775 : ∀ y, F (Φ y) = fun j => F y j + basis_coordinates_mod b (G.M 0) (t j) := by
    intro y; funext j
    rw [← h_le_414 j]
    exact local_statistic_coordinates G _ _ _ _
  have hU : siegel_uniformization_1 Y := G.eventually_norm_sub_fderiv_le_second_variable
  have hU' : siegel_uniformization_1 fun ω => Φ (Y ω) := FiniteMeasureModels.siegel_uniformization_comp_equiv hU Φ
  have e1 := ResidueSums.event_measure_eq_average hU (fun y => F y ∈ S')
  have e2 := ResidueSums.event_measure_eq_average hU' (fun y => F y ∈ S')
  have l1 : thi_100 (fun ω => (fun j : Fin G.N => top G j ω) ∈ S') = thi_100 (fun ω => F (Y ω) ∈ S') := by
    congr 1; funext ω; rw [hF]
  have exists_square_decomposition_of_quartic : thi_100 (fun ω => (fun j : Fin G.N => top G j ω + basis_coordinates_mod b (G.M 0) (t j)) ∈ S') =
      thi_100 (fun ω => F (Φ (Y ω)) ∈ S') := by
    have hF' : ∀ ω (j : Fin G.N), top G j ω = F (Y ω) j := fun ω j => congrFun (hF ω) j
    congr 1; funext ω; rw [h_loc_15775]; simp only [hF']
  exact l1.trans (e1.trans (e2.symm.trans exists_square_decomposition_of_quartic.symm))

end com_125.Field.NumberFieldResidues
