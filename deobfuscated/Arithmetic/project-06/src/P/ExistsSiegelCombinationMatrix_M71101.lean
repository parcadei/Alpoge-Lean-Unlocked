import P.AdmissibleHeightIndexOfAdaptedBasis_M21329
import P.ExistsAnalyticInverseAdd_M62924
import P.RadialDerivationBasisFormula_M09782
import P.FinsetSumDerivationsApply_M50162

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open w_arith.MonotoneChainCompleteness w_arith.MonotoneChainCompleteness.is_integral_at_place w_arith.V.SchemeSetting_1 ProperIntegralVariety

namespace has_finite_bad_places

private theorem one_le_valuation_inv {K : Type} [Field K] (O : ValuationSubring K) {c : K}
    (hc : c ∈ O) (hc0 : c ≠ 0) : 1 ≤ O.valuation c⁻¹ := by
  have h1 : O.valuation c ≤ 1 := (O.valuation_le_one_iff c).2 hc
  calc (1 : _) = O.valuation c⁻¹ * O.valuation c := by
        rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
    _ ≤ O.valuation c⁻¹ := mul_le_of_le_one_right' h1

private theorem inverse_ratio_of_factorization {K : Type} [Field K] {κ φ c J : K} (hκ : κ ≠ 0) (hφ : φ ≠ 0)
    (h : κ⁻¹ * φ = c * J) : c ≠ 0 ∧ κ / φ * J = c⁻¹ := by
  have h_loc_7048 : c * J ≠ 0 := h ▸ mul_ne_zero (inv_ne_zero hκ) hφ
  have hc0 : c ≠ 0 := left_ne_zero_of_mul h_loc_7048
  refine ⟨hc0, ?_⟩
  have hφ' : φ = κ * (c * J) := by rw [← h, ← mul_assoc, mul_inv_cancel₀ hκ, one_mul]
  rw [hφ']
  field_simp [right_ne_zero_of_mul h_loc_7048]

private theorem regular_nonzero_of_nonempty {k : Type} [Field k] {V : ProperIntegralVariety k} {D : V.CartierDivisor}
    {U : V.X.affineOpens} {f : V.K} (hU : ∃ x, x ∈ U.1) (hf : D.regular_on_affine U f) : f ≠ 0 := by
  obtain ⟨x, hx⟩ := hU
  rintro rfl
  exact (hf x hx).1 (zero_div _)

private theorem sum_smul_derivation_apply_1 {K : Type} [Field K] [CharZero K] {n : ℕ} (c : Fin n → K)
    (e : Fin n → Derivation ℚ K K) (x : K) : (∑ j, c j • e j) x = ∑ j, c j * e j x := by
  change ((∑ j, c j • e j : Derivation ℚ K K) : K →ₗ[ℚ] K) x = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

private theorem matrix_coordinate_delta {K : Type} [Field K] [CharZero K] {n : ℕ}
    (aev_100 : Module.Basis (Fin n) K (Derivation ℚ K K)) (d : Fin n → Derivation ℚ K K)
    {y : Fin n → K} (hd : ∀ i l, d l (y i) = if i = l then 1 else 0) (l : Fin n) :
    admissible_height_index_of_adapted_basis (fun j => aev_100 j) y l = d l := by
  let C : Matrix (Fin n) (Fin n) K := Matrix.of fun l j => aev_100.repr (d l) j
  have hsum : ∀ l, d l = ∑ j, C l j • aev_100 j := fun l => (aev_100.sum_repr (d l)).symm
  have h_loc_15807 : C * Matrix.of (fun a i => aev_100 a (y i)) = 1 := by
    ext l i
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := hd i l
    rw [hsum l, sum_smul_derivation_apply_1] at h
    simp only [Matrix.of_apply]
    rw [h]
    by_cases intermediate_valuation_condition_holds_2 : i = l
    · subst intermediate_valuation_condition_holds_2; simp
    · simp [intermediate_valuation_condition_holds_2, Ne.symm intermediate_valuation_condition_holds_2]
  have hinv : (Matrix.of fun a i => aev_100 a (y i))⁻¹ = C := Matrix.inv_eq_left_inv h_loc_15807
  unfold admissible_height_index_of_adapted_basis
  rw [hinv, hsum l]

private theorem iterated_derivation_congr {S S' K : Type} [CommRing S] [CommRing S'] [Field K] [Algebra S K]
    [Algebra S' K] {n : ℕ} {δ : Fin n → Derivation S K K} {δ' : Fin n → Derivation S' K K}
    (h : ∀ l x, δ l x = δ' l x) (L : List (Fin n)) (x : K) :
    apply_derivation_list δ L x = apply_derivation_list δ' L x := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change δ a (apply_derivation_list δ L x) = δ' a (apply_derivation_list δ' L x)
    rw [ih, h]

private theorem derivation_jacobian_apply {K : Type} [Field K] [CharZero K] {n : ℕ} (δ : Fin n → Derivation ℚ K K)
    (u : Fin n → K) : der_108 δ u = exists_section_derivative_matrix δ u / ∏ i, u i := by
  rw [← det_log_derivative_matrix, ← Matrix.det_transpose]
  rfl

private theorem exists_siegel_combination_matrix (hC : exists_valuation_center_1) {k : Type} [Field k] [NumberField k]
    {V : ProperIntegralVariety k} {q s : ℕ} (𝒜 : V.PolynomialReconstructionConditions q s) (O : ValuationSubring V.K)
    (hO : ∀ c : ℚ, (c : V.K) ∈ O) : ∃ i, rationals_and_tuple_mem_valuation_subring O (𝒜.t i) := by
  have hk : ∀ c : k, algebraMap k V.K c ∈ O := fun c =>
    rationals_and_tuple_mem_valuation_subring.mem_of_mem_adjoin (t := (Empty.elim : Empty → V.K)) ⟨hO, fun j => j.elim⟩
      (Subalgebra.algebraMap_mem _ c)
  obtain ⟨x, hx⟩ := hC k V O hk
  obtain ⟨i, hi⟩ := 𝒜.covers x
  exact ⟨i, hO, fun j => hx _ ((𝒜.exists_derivation_test_family i (𝒜.t i j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hi)⟩

private theorem frame_valuation_bound_2 {k : Type} [Field k] [NumberField k] {V : ProperIntegralVariety k} {q s : ℕ}
    (𝒜 : V.PolynomialReconstructionConditions q s) {i : Fin (q + 1)} {A : V.CartierDivisor} {m : ℕ} {f σ : V.K}
    (hf : A.regular_on_affine (𝒜.U i) f) (hσ : A.Wei_100 m σ) (O : ValuationSubring V.K)
    (hO : rationals_and_tuple_mem_valuation_subring O (𝒜.t i)) : σ * f ^ m ∈ O := by
  refine hO.mem_of_mem_adjoin (((𝒜.exists_derivation_test_family i) _).1 fun x hx => ?_)
  have hx0 : A.eqn x ≠ 0 := A.cartier_eqn_ne_zero x
  have hsplit : σ * f ^ m = σ * A.eqn x ^ m * (f / A.eqn x) ^ m := by
    rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero m hx0)]
  rw [hsplit]
  exact (localRing_1 x).mul_mem (hσ x) ((localRing_1 x).pow_mem (hf x hx).2.1 m)

end has_finite_bad_places

open has_finite_bad_places in
theorem arithmetic_valuation_1 : has_finite_bad_places := by
  intro hC h_loc_5254 hFE hCF hDF k _ _ V q s 𝒜 aev_100 has_deriv_at_radial_eval
  refine ⟨exists_siegel_combination_matrix hC 𝒜, fun i hU => ⟨fun K φ κ hK hκ => ?_,
    fun A m f σ hf hσ O hO => frame_valuation_bound_2 𝒜 hf hσ O hO⟩⟩
  have h_loc_8506 : κ ≠ 0 := regular_nonzero_of_nonempty hU hκ
  have h_le_170 : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  refine ⟨fun O hO => ?_, fun D h hD hh => ?_⟩
  · obtain ⟨I, c, h_mem_1318, hc⟩ := hCF k V (𝒜.U i) s (𝒜.t i) K (φ • plucker_coordinates 𝒜.τ) κ O hU
      (𝒜.exists_derivation_test_family i) hK hκ hO
    have complex_function_pairing : κ⁻¹ * φ = c * exists_section_derivative_matrix (fun j => aev_100 j) (𝒜.t i ∘ I) :=
      radial_derivation_basis_formula hFE (h_loc_5254 k V) aev_100 has_deriv_at_radial_eval hc
    obtain ⟨hc0, heq⟩ := inverse_ratio_of_factorization h_loc_8506 h_le_170 complex_function_pairing
    refine ⟨I, ?_⟩
    rw [show exists_section_derivative_matrix aev_100 (𝒜.t i ∘ I) = exists_section_derivative_matrix (fun j => aev_100 j) (𝒜.t i ∘ I) from rfl, heq]
    exact one_le_valuation_inv O h_mem_1318 hc0
  · intro O hO
    obtain ⟨I, d, u, hd, ⟨c, h_mem_1318, hc⟩, hu, wed_100⟩ :=
      hDF k V (𝒜.U i) s (𝒜.t i) K D (φ • plucker_coordinates 𝒜.τ) κ h O hU (𝒜.exists_derivation_test_family i) hK hκ hD hh hO
    let y : Fin V.dim → V.K := 𝒜.t i ∘ I
    let d' : Fin V.dim → Derivation ℚ V.K V.K := fun l => (d l).restrictScalars ℚ
    have hd' : ∀ a l, d' l (y a) = if a = l then 1 else 0 := hd
    have complex_function_pairing : κ⁻¹ * φ = c * exists_section_derivative_matrix (fun j => aev_100 j) y :=
      radial_derivation_basis_formula hFE (h_loc_5254 k V) aev_100 has_deriv_at_radial_eval hc
    obtain ⟨hc0, h_loc_24144⟩ := inverse_ratio_of_factorization h_loc_8506 h_le_170 complex_function_pairing
    have h_loc_2026 : exists_section_derivative_matrix d' u = exists_section_derivative_matrix (fun j => aev_100 j) u * (Matrix.of fun j l => d' l (𝒜.τ j)).det :=
      section_derivative_matrix_congr_1 has_deriv_at_radial_eval d' u
    have hjm : exists_section_derivative_matrix (fun j => aev_100 j) y * (Matrix.of fun j l => d' l (𝒜.τ j)).det = 1 :=
      dual_derivation_matrix_identity has_deriv_at_radial_eval d' hd'
    have h_loc_2086 : exists_section_derivative_matrix d' u = exists_section_derivative_matrix d u := rfl
    rw [h_loc_2086] at h_loc_2026
    have key : κ / φ * h * der_108 (fun j => aev_100 j) u = (h * exists_section_derivative_matrix d u / ∏ a, u a) * c⁻¹ := by
      rw [derivation_jacobian_apply, ← h_loc_24144]
      linear_combination (-(κ / φ * h * exists_section_derivative_matrix (fun j => aev_100 j) u / ∏ a, u a)) * hjm +
        (-(h / (∏ a, u a) * (κ / φ * exists_section_derivative_matrix (fun j => aev_100 j) y))) * h_loc_2026
    refine ⟨u, fun a => ?_, ?_⟩
    · rcases hu a with ⟨l, hl⟩ | ⟨L, hlen, hl⟩
      · exact Or.inl ⟨l, hl.symm⟩
      · refine Or.inr ⟨I, L, hlen, ?_⟩
        rw [hl]
        exact iterated_derivation_congr (fun l x => by rw [matrix_coordinate_delta aev_100 d' hd' l]; rfl) L h
    · rw [show der_108 aev_100 u = der_108 (fun j => aev_100 j) u from rfl, key, map_mul]
      exact one_le_mul wed_100 (one_le_valuation_inv O h_mem_1318 hc0)

end w_arith.V.number_field_polynomial_2
