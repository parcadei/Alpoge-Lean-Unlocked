module
public import P.MapNormalizedResidue_M12993

@[expose] public section

noncomputable section
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.Core
namespace w_arith.exists_symplectic_action_with_shift.DifferentialExactness

def rank_power_bound (s g ρ power_bounds_of_rank_le : ℕ) : ℕ := Nat.log 2 (100 * power_bounds_of_rank_le * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s) + 1

theorem power_product_lt_two_pow (s g ρ power_bounds_of_rank_le : ℕ) :
    100 * power_bounds_of_rank_le * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s < 2 ^ rank_power_bound s g ρ power_bounds_of_rank_le :=
  Nat.lt_pow_succ_log_self (by norm_num) _

theorem projective_trace_frame_criterion {γ Φ B : Type} {s A l c W D₀ g ρ m : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B) (𝒜 : integral_parameter_family γ Φ B s A)
    (hA : projective_image_bound_1 𝓜 l c W D₀ 𝒜) (κ : γ → ℤ) (hκ : 𝓜.PolynomialTraceRealization κ) (p : ℕ) [Fact p.Prime] {𝒜' : Type}
    [CommRing 𝒜'] (M : InvertibleGeneratorFrames ℤ 𝒜' s g ρ Φ B) (hfr : ∀ β i, M.fr β i = 𝓜.fr β i) (scaled_root_bound : M.root = 𝓜.root)
    (h_loc_10227 : ∀ β, M.exists_scaled_comparison_maps β = M.gen (𝓜.normalized_coordinate_ratio β))
    (hχ : ∀ (S : Type) [CommRing S] (T : Fin s → TruncatedWittVector p (m + 1) S)
      (Θ : TruncatedWittVector p (m + 1) S), IsUnit (normalized_residue_map κ T 𝓜.dl) → residue_weighted_subobject κ T Θ 𝓜.W = 0 →
      ∃ χ : 𝒜' →+* TruncatedWittVector p (m + 1) S, (∀ i, χ (M.gen (𝓜.fr 𝓜.root i)) = T i) ∧
        ∀ f, normalized_residue_map κ T 𝓜.dl * χ (M.gen f) = residue_weighted_subobject κ T Θ (𝓜.el f))
    (Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin s => m + 1) (f : FramedExponentData B s A) (κ' : ℕ)
    (hloc : M.atlas_exponent_condition p (PrimeLocalAnalysis.padic_matrix_set_transform p) (Int.castRingHom _) l m (D₀ * p ^ m) κ' Q f.1 f.witt_root_ceiling_bounds f.exi_112
      (f.framed_exponent_bound_1 l c W * p ^ m)) :
    ∃ R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1,
      R ∈ weight_filtration_1 p _ _ 1 ((1 * ((D₀ * p ^ m : ℕ) : ℝ) + κ') / (p : ℝ) ^ m) ∧
      R ∈ weight_filtration_1 p _ _ (Sum.elim 0 1) ((0 * ((D₀ * p ^ m : ℕ) : ℝ) + κ') / (p : ℝ) ^ m) ∧
      𝒜.CommonFormallyEtaleHypersurfaceChart κ p (m + 1) f Q R := by
  obtain ⟨CanonicalAnticommutationRelations, h_loc_13804, h_le_5038, h_loc_10868⟩ := hloc
  refine ⟨auxiliary_atlas_polynomial (D₀ * p ^ m) CanonicalAnticommutationRelations, indexed_monomial_weight_estimate p _ _ CanonicalAnticommutationRelations h_loc_13804 h_le_5038 1 1 le_rfl (fun _ => rfl)
    (fun _ => ⟨zero_le_one, le_rfl⟩), indexed_monomial_weight_estimate p _ _ CanonicalAnticommutationRelations h_loc_13804 h_le_5038 (Sum.elim 0 1) 0 zero_le_one
    (fun _ => rfl) (fun _ => ⟨zero_le_one, le_rfl⟩), ?_⟩
  intro S _ _ x Θ Y Z β hD hW hY int_109 hβ
  have hD0 : IsUnit (normalized_residue_map κ (fun v => (x v).coeff 0) 𝒜.D) := by rwa [← constant_coeff_normalized_residue]
  obtain ⟨hu0, eq_zero_of_rat_mul_integral⟩ := hA.2.2.2.2 κ S (fun v => (x v).coeff 0) (Θ.coeff 0)
  obtain ⟨h_loc_12342, hx0⟩ := hu0.1 hD0
  obtain ⟨sublattice_degree_inequalities, two_mul_I_ne_zero, modular_matrix_family, h_loc_7389, h_loc_1151, projective_modification_condition⟩ := eq_zero_of_rat_mul_integral f
  have h_ne_zero_699 : residue_weighted_subobject κ (fun i => (x (.inl i)).coeff 0) (Θ.coeff 0) 𝓜.W = 0 := by
    have h := hW 0 (Nat.succ_pos m)
    rw [weighted_residue_coeff_zero, hA.2.1, map_rename_sum_variables, WittVector.zero_coeff] at h
    exact h
  have h_loc_9617 : IsUnit (normalized_residue_map κ (fun v => WittVector.truncate (m + 1) (x v)) 𝒜.D) := by
    rw [← map_normalized_residue]
    exact is_unit_truncate_of_coeff_zero (K := PrimeLocalAnalysis.padic_matrix_set_transform p) m hD
  obtain ⟨hut, hft⟩ := hA.2.2.2.2 κ (TruncatedWittVector p (m + 1) S) (fun v => WittVector.truncate (m + 1) (x v))
    (WittVector.truncate (m + 1) Θ)
  obtain ⟨h_lt_278, -⟩ := hut.1 h_loc_9617
  obtain ⟨-, -, -, -, polynomial_matrix_identity_and_normalization, h_loc_13541⟩ := hft f
  have h_loc_11380 : residue_weighted_subobject κ (fun i => WittVector.truncate (m + 1) (x (.inl i))) (WittVector.truncate (m + 1) Θ) 𝓜.W = 0 := by
    have h := truncate_eq_of_congruent hW
    rw [map_residue_weighted_subobject, map_zero, hA.2.1, map_rename_sum_variables] at h
    exact h
  obtain ⟨χ, h_loc_18004, h_loc_8197⟩ := hχ S (fun i => WittVector.truncate (m + 1) (x (.inl i))) (WittVector.truncate (m + 1) Θ)
    h_lt_278 h_loc_11380
  have hG : ∀ a, normalized_residue_map κ (fun i => (x (.inl i)).coeff 0) 𝓜.dl * (χ (M.gen a)).coeff 0 =
      residue_weighted_subobject κ (fun i => (x (.inl i)).coeff 0) (Θ.coeff 0) (𝓜.el a) := by
    intro a
    have h := congrArg (fun y => TruncatedWittVector.coeff 0 y) (h_loc_8197 a)
    simp only [truncated_mul_coeff_zero] at h
    rw [← map_normalized_residue (WittVector.truncate (m + 1)) κ (fun i => x (.inl i)) 𝓜.dl,
      ← map_residue_weighted_subobject (WittVector.truncate (m + 1)) κ (fun i => x (.inl i)) Θ (𝓜.el a), truncate_coeff_zero_1,
      truncate_coeff_zero_1, constant_coeff_normalized_residue, weighted_residue_coeff_zero] at h
    exact h
  obtain ⟨-, hinv, -⟩ := hκ S (fun i => (x (.inl i)).coeff 0) (Θ.coeff 0) (fun a => (χ (M.gen a)).coeff 0) h_loc_12342 h_ne_zero_699 hG
  have h_mem_1528 : ∀ i, normalized_residue_map κ (fun v => (x v).coeff 0) 𝒜.D * Y i =
      residue_weighted_subobject κ (fun v => (x v).coeff 0) (Θ.coeff 0) (𝒜.y f i) := by
    intro i
    have h := hY i
    rwa [constant_coeff_normalized_residue, weighted_residue_coeff_zero] at h
  have h_diff : ∀ i, normalized_residue_map κ (fun v => (x v).coeff 0) 𝒜.D * (Z i).coeff 0 =
      residue_weighted_subobject κ (fun v => (x v).coeff 0) (residue_weighted_subobject κ (fun v => (x v).coeff 0) (Θ.coeff 0) (𝒜.exists_rational_intertwiner_of_weight_vanishing f i)) (𝒜.adjoint_conjugate_bracket_coordinates f i) := by
    intro i
    have h := int_109 i 0 (Nat.succ_pos m)
    rwa [WittVector.mul_coeff_zero, constant_coeff_normalized_residue, weighted_residue_coeff_zero, weighted_residue_coeff_zero] at h
  have h_loc_2587 : (Z none).coeff 0 = (x (.inr (f, false))).coeff 0 := by
    have h := h_diff none
    rw [(hA.2.2.1 f).2, residue_weighted_subobject_zero] at h
    exact eq_of_unit_mul_eq hD0 h h_loc_1151
  have h_mem_1290 : Y (.inr (.inl ())) = (x (.inr (f, true))).coeff 0 := eq_of_unit_mul_eq hD0 (h_mem_1528 _) two_mul_I_ne_zero
  have h_loc_20638 : ∀ a, Y (.inl a) = (x (.inr (f, true))).coeff 0 * (χ (M.gen a)).coeff 0 :=
    fun a => eq_mul_of_unit_relations hD0 h_loc_12342 (h_mem_1528 _) (sublattice_degree_inequalities a) (hG a)
  have h_ne_zero_1056 : (x (.inr (f, true))).coeff 0 ^ D₀ * (x (.inr (f, false))).coeff 0 ^ f.framed_exponent_bound_1 l c W * β =
      (χ (M.gen (𝓜.normalized_coordinate_ratio f.1))).coeff 0 ^ l := by
    have h := hβ
    rw [constant_coeff_normalized_residue, weighted_residue_coeff_zero] at h
    exact mul_pow_eq_pow_of_units hD0 h_loc_12342 h h_loc_7389 (hG _)
  have ht : ∀ i, Y (.inr (.inr i)) * (Z (some i)).coeff 0 = (Z none).coeff 0 ^ f.exi_112 := by
    intro i
    have hz := h_diff (some i)
    rw [(hA.2.2.2.1 f i).2, map_rename_sum_variables] at hz
    rw [h_loc_2587]
    exact balance_unit_powers (by omega) hD0 h_loc_12342 (hx0 _) (h_mem_1528 _) (modular_matrix_family i) hz (projective_modification_condition i _) (hG _) (hG _)
      (hinv _).1
  have h_loc_6922 : WittVector.truncate (m + 1) (Z none) = WittVector.truncate (m + 1) (x (.inr (f, false))) := by
    have h := truncate_eq_of_congruent (int_109 none)
    rw [(hA.2.2.1 f).2, residue_weighted_subobject_zero, map_mul, map_normalized_residue, map_residue_weighted_subobject, map_zero] at h
    exact eq_of_unit_mul_eq h_loc_9617 h polynomial_matrix_identity_and_normalization
  have hd : ∀ i, χ (M.gen (M.fr f.1 i)) * WittVector.truncate (m + 1) (Z none) ^ (-f.witt_root_ceiling_bounds i).toNat =
      WittVector.truncate (m + 1) (Z none ^ (f.witt_root_ceiling_bounds i).toNat * Z (some i)) := by
    intro i
    have h := truncate_eq_of_congruent (int_109 (some i))
    rw [(hA.2.2.2.1 f i).2, map_mul, map_normalized_residue, map_residue_weighted_subobject, map_residue_weighted_subobject, map_rename_sum_variables] at h
    rw [hfr, map_mul, map_pow, h_loc_6922]
    exact pow_mul_eq_of_unit_relations h_loc_9617 h_lt_278 h (h_loc_13541 i _) (h_loc_8197 _)
  have hσ : ∀ c, χ (algebraMap ℤ 𝒜' c) = WittVector.truncate (m + 1)
      (WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S) ((Int.castRingHom (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) c)) :=
    fun c => by simp
  have h_loc_3471 := h_loc_10868 S χ (Z none) (fun i => Z (some i)) (fun i => Y (.inr (.inr i))) hσ (h_loc_2587 ▸ hx0 _) ht hd
  have hQx : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun i => (χ (M.gen (M.fr M.root i))).out) Q =
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => x (.inl l)) Q :=
    ev_eq_of_coeff_eq (fun i j hj => by rw [scaled_root_bound, hfr, h_loc_18004, coeff_truncate_out _ hj]) Q
  rw [hQx, h_loc_10227, h_loc_2587] at h_loc_3471
  have h_loc_1186 : (WittVector.teichmuller p (Y (.inr (.inl ())))).coeff 0 = (x (.inr (f, true))).coeff 0 := by
    rw [WittVector.teichmuller_coeff_zero, h_mem_1290]
  have hR : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) (auxiliary_atlas_polynomial (D₀ * p ^ m) CanonicalAnticommutationRelations) =
      (x (.inr (f, true))).coeff 0 ^ (D₀ * p ^ m) * aeval (Sum.elim (fun a => (χ (M.gen a)).coeff 0)
        (witt_coordinate_assignment p (Z none) (fun i => Z (some i)) fun i => Y (.inr (.inr i)))) CanonicalAnticommutationRelations := by
    simp only [ev]
    rw [weighted_relation_eval_smul (D₀ * p ^ m) CanonicalAnticommutationRelations h_loc_13804 _ (fun a => (χ (M.gen a)).coeff 0)
      (witt_coordinate_assignment p (Z none) (fun i => Z (some i)) fun i => Y (.inr (.inr i)))]
    · exact congrArg (· * _) (congrArg (· ^ (D₀ * p ^ m)) h_loc_1186)
    · rintro (a | ⟨o, j⟩ | i)
      · show (WittVector.teichmuller p (Y (.inl a))).coeff 0 =
          (WittVector.teichmuller p (Y (.inr (.inl ())))).coeff 0 * (χ (M.gen a)).coeff 0
        rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, h_mem_1290, h_loc_20638]
      · cases o <;> rfl
      · show (WittVector.teichmuller p (Y (.inr (.inr i)))).coeff 0 = Y (.inr (.inr i))
        rw [WittVector.teichmuller_coeff_zero]
  rw [hR, Nat.add_sub_cancel]
  exact eq_pow_mul_of_unit_pow (hx0 _) h_loc_3471 h_ne_zero_1056

end w_arith.exists_symplectic_action_with_shift.DifferentialExactness

theorem w_arith.exists_symplectic_action_with_shift.DifferentialExactness.differential_exactness_prime_condition : w_arith.exists_symplectic_action_with_shift.DifferentialExactness.number_field_integrality_condition_39 := by
  intro hU h_le_8086 γ Φ B _ _ _ s 𝓜 hs
  obtain ⟨g, -, hUg⟩ := hU γ Φ B s 𝓜
  set c' := rank_power_bound s g 𝓜.W.natDegree (Fintype.card B)
  have hc' : 1 ≤ c' := by
    show 1 ≤ rank_power_bound s g 𝓜.W.natDegree (Fintype.card B)
    unfold rank_power_bound
    omega
  refine ⟨4 * c', 27 * g * s ^ 2 * (4 * c'), by omega, fun l A 𝒜 hA κ hκ p _ hp h_loc_15843 => ?_⟩
  obtain ⟨𝒜', _, M, hfr, scaled_root_bound, h_loc_10227, hχ⟩ := hUg κ hκ
  have : DecidableEq B := Classical.decEq B
  obtain ⟨Q, h_ne_zero_368, h_le_3407, h_mem_1698⟩ := h_le_8086 p ℤ 𝒜' Φ B s g 𝓜.W.natDegree l c' M (Int.castRingHom _) hs hp
    (power_product_lt_two_pow _ _ _ _)
  have projection_intertwines_matrix : (0 : ℝ) < (p : ℝ) ^ 2 ^ l := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have key : ∀ f : FramedExponentData B s A, ∃ R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1,
      R ∈ weight_filtration_1 p _ _ 1 (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      R ∈ weight_filtration_1 p _ _ (Sum.elim 0 1) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      𝒜.CommonFormallyEtaleHypersurfaceChart κ p (2 ^ l + 1) f Q R := by
    intro f
    have hlocal : M.atlas_exponent_condition p (PrimeLocalAnalysis.padic_matrix_set_transform p) (Int.castRingHom _) l (2 ^ l)
        (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q f.1 f.witt_root_ceiling_bounds
        f.exi_112 (f.framed_exponent_bound_1 l (4 * c') (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) := by
      by_cases hk : f.2.1 = 0
      · have h_loc_17384 : f.exi_112 = 0 := by simp [FramedExponentData.exi_112, hk]
        by_cases he : f.witt_root_ceiling_bounds = 0
        · have hN : f.framed_exponent_bound_1 l (4 * c')    (2 ^ l * s * (l + 4 * c') + 4 * c') = 0 := by
            simp [FramedExponentData.framed_exponent_bound_1, hk,      he]
          rw [h_loc_17384, hN, zero_mul, he]
          exact (h_mem_1698 f.1).1
        · have hN : f.framed_exponent_bound_1 l (4 * c')    (2 ^ l * s * (l + 4 * c') + 4 * c') =
              min (l + 4 * c' + ∑ i,        (f.witt_root_ceiling_bounds i).natAbs) (2 ^ l * s * (l + 4 * c') + 4 * c') := by
            simp [FramedExponentData.framed_exponent_bound_1, hk,      he]
          rw [h_loc_17384, hN]
          refine (h_mem_1698 f.1).2.1 f.witt_root_ceiling_bounds ?_
          obtain ⟨i, hi⟩ := Function.ne_iff.1 he
          refine ⟨i, fun hdvd => hi (Int.eq_zero_of_abs_lt_dvd hdvd ?_)⟩
          have hb := (f.2.2 i).2
          have hA' : (A : ℤ) < p := by      exact_mod_cast h_loc_15843
          rw [abs_lt]
          simp only [FramedExponentData.witt_root_ceiling_bounds]
          constructor <;> linarith [hb.1,   hb.2]
      · have h_loc_17384 : f.exi_112 = 1 := by simp [FramedExponentData.exi_112, hk]
        have hN : f.framed_exponent_bound_1 l (4 * c') (2   ^ l * s * (l + 4 * c') + 4 * c') = 2 ^ l * s * (l + 4 * c') + 4 * c' := by
          simp [FramedExponentData.framed_exponent_bound_1, hk]
        rw [h_loc_17384, hN]
        exact (h_mem_1698 f.1).2.2 f.witt_root_ceiling_bounds
    obtain ⟨R, h1, h2, h3⟩ := projective_trace_frame_criterion 𝓜 𝒜 hA κ hκ p M hfr scaled_root_bound h_loc_10227 (hχ p (2 ^ l + 1)) Q f _ hlocal
    refine ⟨R, ?_, ?_, h3⟩
    · convert h1 using 2
      rw [eq_div_iff projection_intertwines_matrix.ne']
      push_cast
      ring
    · convert h2 using 2
      rw [eq_div_iff projection_intertwines_matrix.ne']
      push_cast
      ring
  choose R hR using key
  refine ⟨Q, R, h_ne_zero_368, ?_, hR⟩
  refine mem_iff_support_weight_le.2 fun e he => (mem_iff_support_weight_le.1 h_le_3407 e he).trans (Nat.cast_le.2 ?_)
  have h1 : s * (l + 4 * c' + 1) ≤ 2 * (s * (l + 4 * c')) := by nlinarith
  have h2 : s * (l + 4 * c') ≤ 2 ^ l * s * (l + 4 * c') := by
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  linarith
