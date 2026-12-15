module
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.DomainMul_M02695
public import P.MatrixImageMeasureBound_M58216
public import P.ArithmeticCompatibilityOfThreeComparis_M54693
public import P.MultisetIndexedSubspaceZero_M52913
public import P.SumLogBlockBoundsLe_M52947
public import P.MatrixActionMemOfMapsLe_M07785

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace com_125.Field
open Ari_102 Ari_102.weighted_atlas_transform
namespace GaloisAction_1
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem frame_base_change_smul {D : Type} [Fintype D] (ω : Module.Basis D ℤ (𝓞 L)) {m n : Type} (u : ℤ)
    (t : Matrix m n (𝓞 L)) : derivation_frame_base_change ω ((u : 𝓞 L) • t) = u • derivation_frame_base_change ω t := by
  ext p q
  simp only [derivation_frame_base_change, Matrix.smul_apply, smul_eq_mul]
  rw [mul_assoc, ← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

omit [NumberField L] [IsGalois ℚ L] in
theorem to_field_binary_monomial_row_nat_cast_one (Q : ℕ) (n : ℕ) :
    toF (weighted_atlas_transform.binary_monomial_row ((Q : 𝓞 L), (1 : 𝓞 L)) n) = weighted_atlas_transform.binary_monomial_row ((Q : L), (1 : L)) n := by
  ext u i
  simp [toF, weighted_atlas_transform.binary_monomial_row]

omit [NumberField L] [IsGalois ℚ L] in
theorem map_weighted_linear_form (α β : 𝓞 L) (n : ℕ) :
    toF (weighted_atlas_transform.linear_form_mul_matrix α β n) = weighted_atlas_transform.linear_form_mul_matrix (algebraMap (𝓞 L) L α) (algebraMap (𝓞 L) L β) n := by
  ext i j
  simp only [toF, weighted_atlas_transform.linear_form_mul_matrix, Matrix.map_apply]
  split_ifs <;> simp

omit [NumberField L] [IsGalois ℚ L] in
theorem linear_form_matrix_cast (α β : ℤ) (n : ℕ) :
    (toPol_101 (weighted_atlas_transform.linear_form_mul_matrix α β n) : Matrix _ _ (𝓞 L)) = weighted_atlas_transform.linear_form_mul_matrix (α : 𝓞 L) (β : 𝓞 L) n := by
  ext i j
  simp only [toPol_101, weighted_atlas_transform.linear_form_mul_matrix, Matrix.map_apply]
  split_ifs <;> simp

omit [NumberField L] [IsGalois ℚ L] in
theorem linear_form_matrix_decomposition (Q v : ℕ) (n : ℕ) :
    weighted_atlas_transform.linear_form_mul_matrix (1 : 𝓞 L) (-(Q : 𝓞 L)) n =
      weighted_atlas_transform.linear_form_mul_matrix (1 : 𝓞 L) (v : 𝓞 L) n + ((-((Q : ℤ) + (v : ℤ)) : ℤ) : 𝓞 L) • weighted_atlas_transform.linear_form_mul_matrix (0 : 𝓞 L) 1 n := by
  ext i j
  simp only [weighted_atlas_transform.linear_form_mul_matrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

theorem galois_matrix_entries {h : MaskedCoefficientBounds L} {k : ℕ} (E : h.IntegralUnimodularLifts k) (hg : ∀ v, E.exists_factorial_unit_threshold_of_std v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) (v : Fin k) :
    E.toData_1.g v 0 0 = 1 ∧ E.toData_1.g v 0 1 = ((v : ℕ) : L) ∧ E.toData_1.g v 1 0 = 0 ∧ E.toData_1.g v 1 1 = 1 := by
  rw [E.cast v, hg v]
  simp [toF]

theorem polynomial_criterion_scalar_mul {h : MaskedCoefficientBounds L} {k : ℕ} (E : h.IntegralUnimodularLifts k) (hg : ∀ v, E.exists_factorial_unit_threshold_of_std v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {c : L} (hc : c ≠ 0) : E.toData_1.uniform_polynomial_criterion (c * Q, c) := by
  refine ⟨fun h0 => hc (congrArg Prod.snd h0), fun v => ?_⟩
  obtain ⟨h_loc_19828, hei_103, -, -⟩ := galois_matrix_entries E hg v
  simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, h_loc_19828, hei_103]
  have eva_108 : ((Q + (v : ℕ) : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  push_cast at eva_108
  have : 1 * (c * (Q : L)) + ((v : ℕ) : L) * c = c * ((Q : L) + ((v : ℕ) : L)) := by ring
  rw [this]
  exact mul_ne_zero hc eva_108

theorem indexed_subspace_mono {K : Type} [Field K] {M : Fin_101.{0} K} {k : ℕ} (D : weighted_atlas_transform.Data_1 M k) (e : ℕ)
    {m m' : Multiset (Fin k)} (hm : m ≤ m') : multiset_indexed_subspace D e m e ≤ multiset_indexed_subspace D e m' e := by
  obtain ⟨w, rfl⟩ := Multiset.le_iff_exists_add.1 hm
  induction w using Multiset.induction_on with
  | empty => simp
  | cons a w ih =>
    rw [Multiset.add_cons]
    exact (ih (Multiset.le_add_right _ _)).trans (multiset_indexed_subspace_le_cons D (by omega) a)

theorem indexed_subspace_of_multiset_le {h : MaskedCoefficientBounds L} {k : ℕ} (E : h.IntegralUnimodularLifts k) (hg : ∀ v, E.exists_factorial_unit_threshold_of_std v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {e : ℕ} (he : e ≤ 2 * E.arithmetic_compatibility_of_three_comparisons + 1) {m : Multiset (Fin k)} (hm : m ≤ index_multiset E.toData_1) :
    (multiset_indexed_subspace E.toData_1 e m e).map (weighted_atlas_transform.binary_monomial_row ((Q : L), (1 : L)) e) =
      (E.map_111 e).map (weighted_atlas_transform.binary_monomial_row ((Q : L), (1 : L)) e) := by
  have hoff : E.toData_1.uniform_polynomial_criterion ((Q : L), 1) := by simpa using polynomial_criterion_scalar_mul E hg hQ (one_ne_zero : (1 : L) ≠ 0)
  have htop : (E.toData_1.map_product_le_add_degree_1 e e).map (weighted_atlas_transform.binary_monomial_row ((Q : L), (1 : L)) e) =
      (E.map_111 e).map (weighted_atlas_transform.binary_monomial_row ((Q : L), (1 : L)) e) := by
    rw [← E.toData_1.fiber_eq_map_binary_monomial_1 e hoff.1, E.toData_1.fiber_eq_map_binary_monomial e hoff]
  refine le_antisymm ?_ ?_
  · rw [← htop, ← index_multiset_subspace_eq E.toData_1 he]
    exact int_102.Sub.map_monomial_1 _ (indexed_subspace_mono E.toData_1 e hm)
  · have := indexed_subspace_mono E.toData_1 e (Multiset.zero_le m)
    rw [multiset_indexed_subspace_zero] at this
    exact int_102.Sub.map_monomial_1 _ this


theorem frame_base_change_map {ι κ : Type} [Fintype ι] [Fintype κ] (X : Matrix κ ι (𝓞 L)) (S : h.W.M.Sub ι) :
    DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (derivation_frame_base_change h.ω X) (h.e ι S) = h.e κ (S.map (toF X)) := by
  change int_102.Sub.map (cast_int_matrix ℚ (derivation_frame_base_change h.ω X)) (h.e ι S) = _
  rw [show cast_int_matrix ℚ (derivation_frame_base_change h.ω X) = derivation_frame_base_change h.b (toF X) from (derivation_frame_map_cast h.ω h.b h.b_eq X).symm, h.e_map]

theorem index_multiset_cons_bound {k : ℕ} (E : h.IntegralUnimodularLifts k) (hg : ∀ v, E.exists_factorial_unit_threshold_of_std v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {d : ℕ} (hd : d + 1 ≤ 2 * E.arithmetic_compatibility_of_three_comparisons + 1) (ℓ : Nat.Primes) (v : Fin k)
    (m : Multiset (Fin k)) (hm : v ::ₘ m ≤ index_multiset E.toData_1) :
    h.A.local_matrix_error ℓ (derivation_frame_base_change h.ω (weighted_atlas_transform.binary_monomial_row ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
        (h.e _ (multiset_indexed_subspace E.toData_1 (d + 1) (v ::ₘ m) (d + 1))) +
      (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) *
        ENNReal.ofReal (Fin_101.eta_100 (h.e _ (multiset_indexed_subspace E.toData_1 (d + 1) (v ::ₘ m) (d + 1))) -
          Fin_101.eta_100 (h.e _ (multiset_indexed_subspace E.toData_1 (d + 1) m (d + 1)))) ≤
    h.A.local_matrix_error ℓ (derivation_frame_base_change h.ω (weighted_atlas_transform.binary_monomial_row ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
        (h.e _ (multiset_indexed_subspace E.toData_1 (d + 1) m (d + 1))) := by
  classical
  have hcard : d + 1 ≤ d + Multiset.card (v ::ₘ m) := by rw [Multiset.card_cons]; omega
  obtain ⟨h_loc_19828, hei_103, hlo_156, h_loc_5274⟩ := galois_matrix_entries E hg v
  obtain ⟨s0, hs0⟩ := PrimeMatrixConstructions.exists_left_inverse_linear_form_matrix (isCoprime_one_left : IsCoprime (1 : ℤ) (-(Q : ℤ))) d
  have hu : (Q : ℤ) + ((v : ℕ) : ℤ) ≠ 0 := by omega
  have hX : derivation_frame_base_change h.ω (weighted_atlas_transform.linear_form_mul_matrix (1 : 𝓞 L) ((v : ℕ) : 𝓞 L) d) -
      ((Q : ℤ) + ((v : ℕ) : ℤ)) • derivation_frame_base_change h.ω (weighted_atlas_transform.linear_form_mul_matrix (0 : 𝓞 L) 1 d) =
      derivation_frame_base_change h.ω (weighted_atlas_transform.linear_form_mul_matrix (1 : 𝓞 L) (-(Q : 𝓞 L)) d) := by
    rw [linear_form_matrix_decomposition Q v d, equivariant_domain_closed_under_addition, frame_base_change_smul, neg_smul, ← sub_eq_add_neg]
  refine PrimeMatrices_1.matrix_relation_transfer ℓ _ (derivation_frame_base_change h.ω (weighted_atlas_transform.linear_form_mul_matrix (1 : 𝓞 L) ((v : ℕ) : 𝓞 L) d))
    (derivation_frame_base_change h.ω (weighted_atlas_transform.linear_form_mul_matrix (0 : 𝓞 L) 1 d)) _ hu (derivation_frame_base_change h.ω (toPol_101 s0)) ?_
    (h.e _ (multiset_indexed_subspace E.toData_1 (d + 1) (v ::ₘ m) d)) ?_ ?_ ?_ ?_ ?_
  ·
    have hO : weighted_atlas_transform.linear_form_mul_matrix (1 : 𝓞 L) (-(Q : 𝓞 L)) d = toPol_101 (weighted_atlas_transform.linear_form_mul_matrix (1 : ℤ) (-(Q : ℤ)) d) := by
      rw [linear_form_matrix_cast]; simp
    rw [hX, ← domain_mul, hO, ← Matrix.map_mul, hs0, Matrix.map_one _ (map_zero _) (map_one _), equivariant_domain_map_of_growth]
  · exact OrderHomClass.mono (h.e _) (multiset_indexed_subspace_le_cons E.toData_1 (by omega) v)
  · rw [frame_base_change_map, frame_base_change_map, to_field_binary_monomial_row_nat_cast_one, indexed_subspace_of_multiset_le E hg hQ hd ((Multiset.le_cons_self m v).trans hm),
      indexed_subspace_of_multiset_le E hg hQ hd hm]
  · rw [hX, frame_base_change_map, map_weighted_linear_form]
    simp only [map_one, map_neg, map_natCast]
    change h.e _ (multiset_indexed_subspace E.toData_1 (d + 1) (v ::ₘ m) (d + 1)) ⊓
      int_102.Sub.exi_108 (cast_int_matrix ℚ (derivation_frame_base_change h.ω (weighted_atlas_transform.binary_monomial_row ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))) ⊥ = _
    rw [show cast_int_matrix ℚ (derivation_frame_base_change h.ω (weighted_atlas_transform.binary_monomial_row ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) =
        derivation_frame_base_change h.b (toF (weighted_atlas_transform.binary_monomial_row ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) from (derivation_frame_map_cast h.ω h.b h.b_eq _).symm,
      to_field_binary_monomial_row_nat_cast_one]
    have hb : int_102.Sub.exi_108 (derivation_frame_base_change h.b (weighted_atlas_transform.binary_monomial_row ((Q : L), (1 : L)) (d + 1))) (⊥ : h.A.M.Sub (Unit × h.D)) =
        h.e _ (int_102.Sub.exi_108 (weighted_atlas_transform.binary_monomial_row ((Q : L), (1 : L)) (d + 1)) ⊥) := by
      rw [h.matrix_subspace_compatibility, map_bot]
    rw [hb, ← map_inf]
    congr 1
    have h_loc_17446 : E.toData_1.uniform_polynomial_criterion (-(Q : L), -(1 : L)) := by
      simpa using polynomial_criterion_scalar_mul E hg hQ (neg_ne_zero.2 one_ne_zero : (-1 : L) ≠ 0)
    have hBc := linear_form_map_eq_subspace E.toData_1 (α := (1 : L)) (β := -(Q : L)) h_loc_17446 hcard
    rw [binary_monomial_bound_of_ne_zero (by simp : ((Q : L), (1 : L)) ≠ 0) d]
    dsimp only
    rw [← hBc, int_102.Sub.map_inf_preimage_eq, inf_comm]
  · rw [frame_base_change_map, map_weighted_linear_form]
    apply OrderHomClass.mono (h.e _)
    simp only [map_one, map_natCast]
    rw [indexed_subspace_linear_image E.toData_1 (d + 1) v m d, h_loc_19828, hei_103]
    exact int_102.Sub.map_comap_le_1 _ _
  · rw [frame_base_change_map, map_weighted_linear_form]
    apply OrderHomClass.mono (h.e _)
    simp only [map_zero, map_one]
    exact map_linear_form_le_succ E.toData_1 hcard 0 1


theorem exists_multiset_coefficients {k : ℕ} (E : h.IntegralUnimodularLifts k) (hg : ∀ v, E.exists_factorial_unit_threshold_of_std v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {d : ℕ} (hd : d + 1 ≤ 2 * E.arithmetic_compatibility_of_three_comparisons + 1) (m : Multiset (Fin k))
    (hm : m ≤ index_multiset E.toData_1) :
    ∃ c : Fin k → ℝ, (∀ v, 0 ≤ c v) ∧
      ∑ v, c v = Fin_101.eta_100 (h.e _ (multiset_indexed_subspace E.toData_1 (d + 1) m (d + 1))) - Fin_101.eta_100 (h.e _ (E.map_111 (d + 1))) ∧
      ∀ ℓ : Nat.Primes, h.A.local_matrix_error ℓ (derivation_frame_base_change h.ω (weighted_atlas_transform.binary_monomial_row ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
          (h.e _ (multiset_indexed_subspace E.toData_1 (d + 1) m (d + 1))) +
          ENNReal.ofReal (∑ v : Fin k, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * c v) ≤
        h.A.local_matrix_error ℓ (derivation_frame_base_change h.ω (weighted_atlas_transform.binary_monomial_row ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) (h.e _ (E.map_111 (d + 1))) := by
  classical
  induction m using Multiset.induction_on with
  | empty =>
    refine ⟨0, fun _ => le_rfl, ?_, fun ℓ => ?_⟩
    · simp [multiset_indexed_subspace_zero]
    · simp [multiset_indexed_subspace_zero]
  | cons v m ih =>
    obtain ⟨c, hc0, hcs, hτ⟩ := ih ((Multiset.le_cons_self m v).trans hm)
    have hei_103 := OrderHomClass.mono (h.e (Fin (d + 1)))
      (multiset_indexed_subspace_le_cons E.toData_1 (e := d + 1) (N := d + 1) (m := m) (by omega) v)
    set Δ : ℝ := Fin_101.eta_100 (h.e _ (multiset_indexed_subspace E.toData_1 (d + 1) (v ::ₘ m) (d + 1))) -
      Fin_101.eta_100 (h.e _ (multiset_indexed_subspace E.toData_1 (d + 1) m (d + 1))) with hΔ
    have h_ne_zero_829 : 0 ≤ Δ := by rw [hΔ]; linarith [Fin_101.ratio_multiplier_mono hei_103]
    refine ⟨fun w => c w + if w = v then Δ else 0, fun w => ?_, ?_, fun ℓ => ?_⟩
    · show 0 ≤ c w + (if w = v then Δ else 0)
      split_ifs <;> linarith [hc0 w]
    · rw [Finset.sum_add_distrib, hcs, Finset.sum_ite_eq' Finset.univ v,
        if_pos (Finset.mem_univ v), hΔ]
      ring
    · have exists_square_parameter_configuration := index_multiset_cons_bound h E hg hQ hd ℓ v m hm
      have hsum : ∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * (c w + if w = v then Δ else 0) =
          (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Δ +
            ∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w := by
        simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq' Finset.univ v,
          Finset.mem_univ, if_true]
        ring
      rw [hsum]
      have hq : ENNReal.ofReal ((padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Δ) =
          (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) * ENNReal.ofReal Δ := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      calc _ ≤ h.A.local_matrix_error ℓ (derivation_frame_base_change h.ω (weighted_atlas_transform.binary_monomial_row ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
              (h.e _ (multiset_indexed_subspace E.toData_1 (d + 1) (v ::ₘ m) (d + 1))) +
            ((padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) * ENNReal.ofReal Δ +
              ENNReal.ofReal (∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w)) := by
            rw [← hq]; exact add_le_add le_rfl ENNReal.ofReal_add_le
        _ = (h.A.local_matrix_error ℓ (derivation_frame_base_change h.ω (weighted_atlas_transform.binary_monomial_row ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
              (h.e _ (multiset_indexed_subspace E.toData_1 (d + 1) (v ::ₘ m) (d + 1))) +
            (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) * ENNReal.ofReal Δ) +
              ENNReal.ofReal (∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w) := by
            rw [add_assoc]
        _ ≤ h.A.local_matrix_error ℓ (derivation_frame_base_change h.ω (weighted_atlas_transform.binary_monomial_row ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
              (h.e _ (multiset_indexed_subspace E.toData_1 (d + 1) m (d + 1))) +
              ENNReal.ofReal (∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w) :=
            add_le_add exists_square_parameter_configuration le_rfl
        _ ≤ _ := hτ ℓ


theorem product_rank_difference_bound {k : ℕ} (E : h.IntegralUnimodularLifts k) (hg : ∀ v, E.exists_factorial_unit_threshold_of_std v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {e : ℕ} (he₁ : 1 ≤ e) (he : e ≤ 2 * E.arithmetic_compatibility_of_three_comparisons) :
    Real.log Q * (Fin_101.eta_100 (E.toData_1.map_product_le_add_degree_1 e e) - Fin_101.eta_100 (E.map_111 e)) ≤
      h.A.local_component_lifting (derivation_frame_base_change h.ω (weighted_atlas_transform.binary_monomial_row ((Q : 𝓞 L), (1 : 𝓞 L)) e)) (h.e (Fin e) (E.map_111 e)) / Fintype.card h.D := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  have hd : d + 1 ≤ 2 * E.arithmetic_compatibility_of_three_comparisons + 1 := by omega
  obtain ⟨c, hc0, hcs, hτ⟩ := exists_multiset_coefficients h E hg hQ hd (index_multiset E.toData_1) le_rfl
  rw [index_multiset_subspace_eq E.toData_1 hd, h.rank_map_eq_card_mul, h.rank_map_eq_card_mul] at hcs
  rw [index_multiset_subspace_eq E.toData_1 hd] at hτ
  have h_loc_7434 : h.W.GeneratedSublattice (E.map_111 (d + 1)) := by
    unfold weighted_atlas_transform.Data_1.map_111
    exact weighted_atlas_transform.PolynomialMatrices_2.generated_sublattice_finset_inf fun v =>
      int_102.GeneratedSublattice.map _ (weighted_atlas_transform.PolynomialMatrixFamilies.generated_sublattice_product fun _ => (E.fin v).2 _)
  have hw : h.A.GeneratedSublattice (h.e _ (E.map_111 (d + 1))) := h.generated_sublattice_restrict_scalars _ h_loc_7434
  have hE := h.deg.summable (derivation_frame_base_change h.ω (weighted_atlas_transform.binary_monomial_row ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) _ hw
  have h1 : ∀ ℓ : Nat.Primes, ∑ v : Fin k, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * c v ≤
      h.A.prime_subspace_weight ℓ (derivation_frame_base_change h.ω (weighted_atlas_transform.binary_monomial_row ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) (h.e _ (E.map_111 (d + 1))) := fun ℓ => by
    rw [DenseRationalPlaceSystem.matrix_weight_eq_to_real]
    exact (ENNReal.ofReal_le_iff_le_toReal (DenseRationalPlaceSystem.prime_bound_sum_ne_top ℓ hE)).1 (le_trans le_add_self (hτ ℓ))
  have hu : ∀ v : Fin k, (Q : ℤ) + ((v : ℕ) : ℤ) ≠ 0 := fun v => by omega
  set s : Finset Nat.Primes := Finset.univ.biUnion fun v : Fin k =>
    (PrimeMatrixConstructions.finite_common_prime_divisors (hu v)).toFinset with hs
  have exh_100 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h2 : ∀ v : Fin k, Real.log Q ≤ ∑ ℓ ∈ s, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Real.log ℓ := by
    intro v
    rw [PrimeMatrixConstructions.sum_log_mul_factorization_eq_log (s := s) (u := (Q : ℤ) + ((v : ℕ) : ℤ)) (fun ℓ hℓ => by
      rw [hs, Finset.mem_biUnion]
      exact ⟨v, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 hℓ⟩)]
    apply Real.log_le_log (by exact_mod_cast hQ)
    push_cast
    rw [abs_of_nonneg (by positivity)]
    linarith [(Nat.cast_nonneg (v : ℕ) : (0 : ℝ) ≤ (v : ℕ))]
  have h3 : ∑ ℓ ∈ s, Real.log ℓ * h.A.prime_subspace_weight ℓ (derivation_frame_base_change h.ω (weighted_atlas_transform.binary_monomial_row ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
      (h.e _ (E.map_111 (d + 1))) ≤ h.A.local_component_lifting (derivation_frame_base_change h.ω (weighted_atlas_transform.binary_monomial_row ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
      (h.e _ (E.map_111 (d + 1))) :=
    Summable.sum_le_tsum s (fun ℓ _ => mul_nonneg (exh_100 ℓ) (by rw [DenseRationalPlaceSystem.matrix_weight_eq_to_real]; exact ENNReal.toReal_nonneg))
      (DenseRationalPlaceSystem.summable_log_prime_matrix_measure hE)
  have hcard : (0 : ℝ) < Fintype.card h.D := by
    haveI : Nonempty h.D := h.ω.index_nonempty
    exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hcard]
  calc Real.log Q * (Fin_101.eta_100 (E.toData_1.map_product_le_add_degree_1 (d + 1) (d + 1)) - Fin_101.eta_100 (E.map_111 (d + 1))) * Fintype.card h.D
      = ∑ v, c v * Real.log Q := by rw [← Finset.sum_mul, hcs]; ring
    _ ≤ ∑ v, c v * ∑ ℓ ∈ s, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Real.log ℓ :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h2 v) (hc0 v)
    _ = ∑ ℓ ∈ s, Real.log ℓ * ∑ v : Fin k, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * c v := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun v _ => by ring
    _ ≤ ∑ ℓ ∈ s, Real.log ℓ * h.A.prime_subspace_weight ℓ (derivation_frame_base_change h.ω (weighted_atlas_transform.binary_monomial_row ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
          (h.e _ (E.map_111 (d + 1))) :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h1 ℓ) (exh_100 ℓ)
    _ ≤ _ := h3

end GaloisAction_1
end com_125.Field

