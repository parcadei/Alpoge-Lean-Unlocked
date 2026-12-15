module
public import P.ImageEqInf_M69161
public import P.IntegralBasisReductionMono_M86804
public import P.NonemptyBlowupComparison_M90683
public import P.PrimePowerLocalization_M76872
public import P.RelPowNeTop_M33814

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace com_125.Field
open Ari_102

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : PadicComplexValuation L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (prime_ideal_data : RelativeMeasureTransfer (h.A.pl p.1.P).T h.ω p.1.P p.1.pol_102 u f)

theorem subspace_measure_formula {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    Fin_101.eta_100 (M := (h.A.res p.1.P).M) (h.integral_basis_reduction p.1.ι S) = Fin_101.eta_100 S := by
  haveI : p.1.pol_102.IsPrime := RingHom.ker_isPrime p.1.ι
  obtain ⟨d⟩ := PrimeIdealApproximation.nonempty_blowup_comparison h p.2 p.1.pol_102 (prime_mem_ker p.1.ι)
  have e1 := GaloisDescent_3.prime_power_localization h p d.prime_ideal_data d.ε d.hε d.congruent_one_pow d.hε0 d.hu d.hu' d.hcard
    (1 : Matrix κ κ (𝓞 L)) S
  rw [Matrix.map_one _ (map_zero _) (map_one _), int_102.Sub.map_one_1, int_102.Sub.map_one_1,
    OrderIso.apply_symm_apply] at e1
  rw [e1]
  exact (h.exists_prime_approximation p d.prime_ideal_data d.ε d.hε d.congruent_one_pow d.hε0 d.hu d.hu' d.hcard S).2

theorem prime_separator_power_condition (ε : ℕ → 𝓞 L) (hε : adic_sequence_condition p.1.P ε) (congruent_one_pow : ∀ N : ℕ, ε N - 1 ∈ p.1.pol_102 ^ N)
    (hε0 : ∀ (N : ℕ) (h_arg_14111 : Ideal (𝓞 L)), h_arg_14111.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_arg_14111 → h_arg_14111 ≠ p.1.pol_102 →
      ε N ∈ h_arg_14111 ^ N)
    (hu : subobject_family_compatible (h.A.pl p.1.P).T h.ω ε u) (hu' : subobject_family_compatible (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.pol_102) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    Fin_101.eta_100 (M := (h.A.res p.1.P).M) ((h.integral_basis_reduction p.1.ι S).map (t.map p.1.ι)) =
      prime_ideal_data.T'.exi_111 (prime_ideal_data.iso κ' (((prime_ideal_data.iso κ).symm (h.transport_subspace p prime_ideal_data S)).map t)) := by
  exact GaloisDescent_3.prime_power_localization h p prime_ideal_data ε hε congruent_one_pow hε0 hu hu' hcard t S

theorem prime_separator_congruence (ε : ℕ → 𝓞 L) (hε : adic_sequence_condition p.1.P ε) (congruent_one_pow : ∀ N : ℕ, ε N - 1 ∈ p.1.pol_102 ^ N)
    (hε0 : ∀ (N : ℕ) (h_arg_14111 : Ideal (𝓞 L)), h_arg_14111.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_arg_14111 → h_arg_14111 ≠ p.1.pol_102 →
      ε N ∈ h_arg_14111 ^ N)
    (hu : subobject_family_compatible (h.A.pl p.1.P).T h.ω ε u) (hu' : subobject_family_compatible (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.pol_102) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (h.A.res p.1.P).M.rel (h.integral_basis_reduction p.1.ι (S.map (toF t))) ((h.integral_basis_reduction p.1.ι S).map (t.map p.1.ι)) ≤
      prime_ideal_data.T'.rel (h.transport_subspace p prime_ideal_data (S.map (toF t))) (prime_ideal_data.iso κ' (((prime_ideal_data.iso κ).symm (h.transport_subspace p prime_ideal_data S)).map t)) := by
  set Y := h.integral_basis_reduction p.1.ι (S.map (toF t)) with h_loc_21456
  set Z := (h.integral_basis_reduction p.1.ι S).map (t.map p.1.ι) with h_arg_7554
  set B' := h.transport_subspace p prime_ideal_data (S.map (toF t)) with hB'
  set X := prime_ideal_data.iso κ' (((prime_ideal_data.iso κ).symm (h.transport_subspace p prime_ideal_data S)).map t) with h_loc_21112
  have h_le_5853 : Z ≤ Y := h.map_basis_reduction_le p.1.ι p.2 t S
  have log_height_add_le_of_finrank_le := (h.A.res p.1.P).M.rel_add (bot_le : (⊥ : (h.A.res p.1.P).M.toint_102.Sub κ') ≤ Z) h_le_5853
  have h_ne_125 : (h.A.res p.1.P).M.rel Y Z ≠ ⊤ := Fin_101.rel_ne_top_of_generic_fiberwise Y Z
  have h_loc_4560 : (h.A.res p.1.P).M.rel Z ⊥ ≠ ⊤ := Fin_101.rel_ne_top_of_generic_fiberwise Z ⊥
  have h_lt_135 : Fin_101.eta_100 (M := (h.A.res p.1.P).M) Y = ((h.A.res p.1.P).M.rel Y Z).toReal +
      Fin_101.eta_100 (M := (h.A.res p.1.P).M) Z := by
    change ((h.A.res p.1.P).M.rel Y ⊥).toReal = _ + ((h.A.res p.1.P).M.rel Z ⊥).toReal
    rw [log_height_add_le_of_finrank_le, ENNReal.toReal_add h_ne_125 h_loc_4560]
  have hY : Fin_101.eta_100 (M := (h.A.res p.1.P).M) Y = prime_ideal_data.T'.exi_111 B' := by
    rw [h_loc_21456, h.subspace_measure_formula p (S.map (toF t))]
    exact (h.exists_prime_approximation p prime_ideal_data ε hε congruent_one_pow hε0 hu hu' hcard (S.map (toF t))).2.symm
  have int_109 : Fin_101.eta_100 (M := (h.A.res p.1.P).M) Z = prime_ideal_data.T'.exi_111 X :=
    GaloisDescent_3.prime_power_localization h p prime_ideal_data ε hε congruent_one_pow hε0 hu hu' hcard t S
  have hXC : X ∈ prime_ideal_data.T'.C κ' := prime_ideal_data.matrix_class_compat t _ (h.exists_prime_approximation p prime_ideal_data ε hε congruent_one_pow hε0 hu hu' hcard S).1.1
  have hcf : prime_ideal_data.T'.rel X (prime_ideal_data.T'.exists_uniform_valuation_bound_of_is_algebraic 1 (prime_ideal_data.T'.o.pow κ')) ≠ ⊤ := FiniteMatrix_5.rel_pow_ne_top hXC 1
  have h_loc_16003 := RelativeSubmoduleMeasure.rel_triangle_1 _ B' X (prime_ideal_data.T'.exists_uniform_valuation_bound_of_is_algebraic 1 (prime_ideal_data.T'.o.pow κ'))
  by_cases hb : prime_ideal_data.T'.rel B' X = ⊤
  · rw [hb]; exact le_top
  rw [← ENNReal.toReal_le_toReal h_ne_125 hb]
  have h1 : prime_ideal_data.T'.exi_111 B' ≤ (prime_ideal_data.T'.rel B' X).toReal + prime_ideal_data.T'.exi_111 X := by
    unfold Closed_1.exi_111
    rw [← ENNReal.toReal_add hb hcf]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb, hcf⟩) h_loc_16003
  linarith

theorem subspace_independent_of_decidable_eq {P : Nat.Primes} (ι : 𝓞 L →+* prime_field_alg_closure P) {κ : Type} [Fintype κ] (i₁ i₂ : DecidableEq κ)
    (S : h.W.M.Sub κ) : (letI := i₁; h.integral_basis_reduction ι S) = (letI := i₂; h.integral_basis_reduction ι S) := by
  cases Subsingleton.elim i₁ i₂
  rfl

def prime_local_projector (ε : ℕ → 𝓞 L) (hε : adic_sequence_condition p.1.P ε) (congruent_one_pow : ∀ N : ℕ, ε N - 1 ∈ p.1.pol_102 ^ N)
    (hε0 : ∀ (N : ℕ) (h_arg_14111 : Ideal (𝓞 L)), h_arg_14111.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_arg_14111 → h_arg_14111 ≠ p.1.pol_102 →
      ε N ∈ h_arg_14111 ^ N)
    (hu : subobject_family_compatible (h.A.pl p.1.P).T h.ω ε u) (hu' : subobject_family_compatible (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.pol_102) = (p.1.P : ℕ) ^ f) : GradedCoefficientSystem (h.pri_103 p prime_ideal_data ε hε congruent_one_pow hε0 hu hu' hcard) p.1.ι (h.A.res p.1.P).M where
  ker := rfl
  diagonal_eq_one_1 := (h.A.res p.1.P).mass
  red {κ} _ := by
    classical
    exact ⟨h.integral_basis_reduction p.1.ι, fun _ _ hS => h.integral_basis_reduction_mono p.1.ι hS⟩
  eventually_exists_bounded_ratio_multiplier_1 S := by
    classical
    exact h.subspace_measure_formula p S
  red_top := (h.subspace_independent_of_decidable_eq p.1.ι _ _ ⊤).trans (h.integral_basis_reduction_top p.1.ι)
  scalar_extension_subspace_comparison S S' := by
    classical
    exact (h.subspace_independent_of_decidable_eq p.1.ι _ _ _).trans (h.integral_reduction_sum_index p.1.ι p.2 S S')
  relation_bound_map_int_matrix t S := by
    classical
    exact h.map_basis_reduction_le p.1.ι p.2 t S
  integral_matrix_action t S := by
    classical
    exact h.prime_separator_congruence p prime_ideal_data ε hε congruent_one_pow hε0 hu hu' hcard t S
  matrix_submodule_compatibility_3 t S := by
    classical
    exact h.prime_separator_power_condition p prime_ideal_data ε hε congruent_one_pow hε0 hu hu' hcard t S

end Ext

end com_125.Field
