import Mathlib
import P.PadicComplexValuation_M55511
import P.CoeffMem_M79770

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition
open Matrix

section h_arg_11726
variable {K : Type} [Field K] (v : Val K)

theorem valuation_nat_cast_le_one (m : ℕ) : v.ν (m : K) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih => push_cast; exact (v.nonarchimedean_sum_le_one_mul _ _).trans (max_le ih (by simp))

theorem valuation_int_cast_le_one_6 (m : ℤ) : v.ν (m : K) ≤ 1 := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · simpa using valuation_nat_cast_le_one v k
  · simpa using valuation_nat_cast_le_one v k

theorem valuation_trace_le {M : ℕ} {r : ℝ} (hr : 0 ≤ r) {A : transform_compatible M K} (h : SeparatingLevelCoordinates v r A) : v.ν A.trace ≤ r := by
  show v.ν (∑ i, A i i) ≤ r
  exact log_sum_le_weighted_fibre_sum _ hr fun i _ => h i i

theorem basis_vector_bounded {M : ℕ} (k : Fin M) : Ari_100 v 1 (Pi.single k (1 : K)) := by
  intro i
  by_cases h : i = k
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem valuation_scalar_le_of_smul {M : ℕ} {x : complex_coordinate_condition M K} (hx : x ≠ 0) (β : K) {B : ℝ} (h : ∀ σ, 0 ≤ σ → Ari_100 v σ x → Ari_100 v (B * σ) (β • x)) :
    v.ν β ≤ B := by
  obtain ⟨p, hp⟩ : ∃ p, x p ≠ 0 := by
    by_contra hc; push_neg at hc; exact hx (funext hc)
  have eva_108 : (Finset.univ : Finset (Fin M)).Nonempty := ⟨p, Finset.mem_univ _⟩
  set σ := Finset.univ.sup' eva_108 fun k => v.ν (x k)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup' eva_108 fun k => v.ν (x k)
  have hσ : Ari_100 v σ x := fun k => Finset.le_sup' (fun k => v.ν (x k)) (Finset.mem_univ k)
  have h_le_1770 : 0 < σ := lt_of_lt_of_le (v.ν.pos hp) (hσ p)
  have := h σ h_le_1770.le hσ q
  rw [Pi.smul_apply, smul_eq_mul, map_mul, ← hq] at this
  exact le_of_mul_le_mul_right this h_le_1770

end h_arg_11726

section h_arg_5652
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] (v : Val K)

theorem adjoint_preserves_bounds {s : ℝ} (hs : 0 ≤ s) {x : complex_coordinate_condition n K} (hx : Ari_100 v s x) : SeparatingLevelCoordinates v s (ad L K x) := by
  intro i j
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact log_sum_le_weighted_fibre_sum _ hs fun k _ => by
    rw [map_mul]
    exact (mul_le_mul (hx k) (valuation_int_cast_le_one_6 v _) (v.ν.nonneg _) hs).trans (by rw [mul_one])

theorem killing_matrix_eq_cast_trace : scaled_mul_mem_filtration L K = (Int.castRingHom K).mapMatrix (Matrix.of fun i j => (L.c i * L.c j).trace) := by
  ext i j; simp [scaled_mul_mem_filtration]

theorem integral_form_det_bound : v.ν (scaled_mul_mem_filtration L K).det ≤ 1 := by
  rw [killing_matrix_eq_cast_trace, ← RingHom.map_det]; exact valuation_int_cast_le_one_6 v _

theorem valuation_adjugate_entry_le_one (i j : Fin n) : v.ν ((scaled_mul_mem_filtration L K).adjugate i j) ≤ 1 := by
  rw [killing_matrix_eq_cast_trace, ← RingHom.map_adjugate]; exact valuation_int_cast_le_one_6 v _

variable {c : ℕ} {b : ℝ}

theorem exists_uniform_inverse_valuation_bound (h : AffineRelationSystem L v c b) : 1 ≤ b ∧ 0 < v.ν (scaled_mul_mem_filtration L K).det ∧ (v.ν (scaled_mul_mem_filtration L K).det)⁻¹ ≤ b ∧
    ∀ m : ℕ, 0 < m → m ≤ 2 * c → (v.ν (m : K))⁻¹ ≤ b := by
  obtain ⟨-, h2⟩ := h
  rw [map_mul] at h2
  have hF := valuation_nat_cast_le_one v (2 * c).factorial
  have hD := integral_form_det_bound (L := L) v
  have hF0 := v.ν.nonneg ((2 * c).factorial : K)
  have hD0 := v.ν.nonneg (scaled_mul_mem_filtration L K).det
  have hb : 0 ≤ b := by
    by_contra hb; push_neg at hb
    have : b * (v.ν ((2 * c).factorial : K) * v.ν (scaled_mul_mem_filtration L K).det) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hb.le (mul_nonneg hF0 hD0)
    linarith
  have h_loc_6066 : 0 < v.ν (scaled_mul_mem_filtration L K).det := by
    rcases hD0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero, mul_zero] at h2; linarith
  refine ⟨?_, h_loc_6066, ?_, ?_⟩
  · nlinarith [mul_le_one₀ hF hD0 hD]
  · rw [inv_le_iff_one_le_mul₀ h_loc_6066]
    nlinarith [mul_nonneg (mul_nonneg hb (sub_nonneg.2 hF)) hD0]
  · intro m hm parabolic_automorphism_and_mul_inv
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hm parabolic_automorphism_and_mul_inv
    have hmp : 0 < v.ν (m : K) := by
      have : v.ν ((2 * c).factorial : K) * v.ν (scaled_mul_mem_filtration L K).det > 0 := by
        by_contra hc; push_neg at hc; nlinarith
      have hF' : 0 < v.ν ((2 * c).factorial : K) := pos_of_mul_pos_left this hD0
      rw [hk, Nat.cast_mul, map_mul] at hF'
      exact pos_of_mul_pos_left hF' (v.ν.nonneg _)
    rw [hk, Nat.cast_mul, map_mul] at h2
    have val_151 := valuation_nat_cast_le_one v k
    rw [inv_le_iff_one_le_mul₀ hmp]
    calc (1 : ℝ) ≤ b * (v.ν (m : K) * v.ν (k : K) * v.ν (scaled_mul_mem_filtration L K).det) := h2
      _ ≤ b * (v.ν (m : K) * 1 * 1) := by
        apply mul_le_mul_of_nonneg_left _ hb
        apply mul_le_mul (mul_le_mul_of_nonneg_left val_151 (v.ν.nonneg _)) hD hD0 (by positivity)
      _ = b * v.ν (m : K) := by ring

theorem inverse_killing_bound (h : AffineRelationSystem L v c b) {y : complex_coordinate_condition n K} {s : ℝ} (hs : 0 ≤ s) (hy : Ari_100 v s (scaled_mul_mem_filtration L K *ᵥ y)) : Ari_100 v (b * s) y := by
  obtain ⟨hb, h_loc_6066, h_loc_20842, -⟩ := exists_uniform_inverse_valuation_bound v h
  have h1 : (scaled_mul_mem_filtration L K).det • y = (scaled_mul_mem_filtration L K).adjugate *ᵥ (scaled_mul_mem_filtration L K *ᵥ y) := by
    rw [mulVec_mulVec, Matrix.adjugate_mul, smul_matrix_mul_vec, one_mulVec]
  have h2 : Ari_100 v (1 * s) ((scaled_mul_mem_filtration L K).adjugate *ᵥ (scaled_mul_mem_filtration L K *ᵥ y)) :=
    SeparatingLevelCoordinates.exi_110 (fun i j => valuation_adjugate_entry_le_one v i j) hy zero_le_one hs
  intro l
  have := h2 l
  rw [← h1, one_mul, Pi.smul_apply, smul_eq_mul, map_mul] at this
  have uniform_points_of_field_descent : v.ν (y l) ≤ s / v.ν (scaled_mul_mem_filtration L K).det := by rw [le_div_iff₀ h_loc_6066]; linarith
  calc v.ν (y l) ≤ s / v.ν (scaled_mul_mem_filtration L K).det := uniform_points_of_field_descent
    _ = (v.ν (scaled_mul_mem_filtration L K).det)⁻¹ * s := by ring
    _ ≤ b * s := mul_le_mul_of_nonneg_right h_loc_20842 hs

end h_arg_5652

section h_arg_8432
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] [CharZero K] {T : Submodule K (complex_coordinate_condition n K)} (R : EquivariantProjection L T) (v : Val K)

theorem weight_is_integer {c : ℕ} {a : complex_coordinate_condition n K} (ha : a ∈ T) (hz : IntegralMatrixRealization L c a) (j : Fin R.m) : ∃ k : ℤ, R.α j a = k := by
  by_contra hk
  push_neg at hk
  have exi_115 : R.z j ∈ Module.End.eigenspace (ad L K a).mulVecLin (R.α j a) := by
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, ((R.isolate_weight_component a ha).2 j).1]
  have combine_arithmetic_bounds : R.z j ∈ ⨆ μ ∈ ((fun k : ℤ => (k : K)) '' Set.Icc (-c : ℤ) c), Module.End.eigenspace (ad L K a).mulVecLin μ := by
    have : R.z j ∈ (⊤ : Submodule K (complex_coordinate_condition n K)) := Submodule.mem_top
    rw [← hz] at this
    have hle : (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L a i) ≤
        ⨆ μ ∈ ((fun k : ℤ => (k : K)) '' Set.Icc (-c : ℤ) c), Module.End.eigenspace (ad L K a).mulVecLin μ :=
      iSup₂_le fun k hk => le_iSup₂_of_le (f := fun μ (_ : μ ∈ ((fun k : ℤ => (k : K)) '' Set.Icc (-c : ℤ) c)) =>
        Module.End.eigenspace (ad L K a).mulVecLin μ) (k : K) ⟨k, hk, rfl⟩ le_rfl
    exact hle this
  have hnot : R.α j a ∉ ((fun k : ℤ => (k : K)) '' Set.Icc (-c : ℤ) c) := by
    rintro ⟨k, -, hk'⟩; exact hk k hk'.symm
  have hd := (Module.End.eigenspaces_iSupIndep (ad L K a).mulVecLin).disjoint_biSup hnot
  have := Submodule.disjoint_def.1 hd _ exi_115 combine_arithmetic_bounds
  exact basis_coordinate_ne_zero R j this

theorem adjoint_spectral_decomposition {s : complex_coordinate_condition n K} (hs : s ∈ T) : ad L K s = ∑ j, R.α j s • R.π j := by
  refine matrix_ext_of_mul_vec_eq fun y => ?_
  rw [adjoint_mul_vec_eq_weight_sum R hs, Matrix.sum_mulVec]
  simp only [smul_matrix_mul_vec]

theorem arithmetic_family_of_integral_realization {c : ℕ} {b : ℝ} (ok : AffineRelationSystem L v c b) (hπ : ∀ i, SeparatingLevelCoordinates v b (R.π i)) {a : complex_coordinate_condition n K} (ha : a ∈ T)
    (hz : IntegralMatrixRealization L c a) : Ari_100 v (b * b) a := by
  obtain ⟨hb, -⟩ := exists_uniform_inverse_valuation_bound v ok
  refine inverse_killing_bound v ok (by linarith) fun k => ?_
  have e1 : (scaled_mul_mem_filtration L K *ᵥ a) k = Pi.single k 1 ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ a := by rw [single_dotProduct, one_mul]
  rw [e1, finite_scale_index.L.dot_killing_mul_vec_eq_trace_2, adjoint_spectral_decomposition R ha, Finset.mul_sum, Matrix.trace_sum]
  refine log_sum_le_weighted_fibre_sum _ (by linarith) fun j _ => ?_
  obtain ⟨m, hm⟩ := weight_is_integer R ha hz j
  rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, map_mul, hm]
  have h1 := valuation_trace_le v (by linarith : (0 : ℝ) ≤ 1 * b)
    (SeparatingLevelCoordinates.mul (adjoint_preserves_bounds (L := L) v zero_le_one (basis_vector_bounded v k)) (hπ j) zero_le_one (by linarith))
  calc v.ν (m : K) * v.ν (ad L K (Pi.single k 1) * R.π j).trace ≤ 1 * (1 * b) :=
        mul_le_mul (valuation_int_cast_le_one_6 v m) h1 (v.ν.nonneg _) zero_le_one
    _ = b := by ring

end h_arg_8432

section h_arg_1269
variable {n n' : ℕ} {L : IntegralLieBracket n} {L' : IntegralLieBracket n'} {K : Type} [Field K] [CharZero K]

def bracket_coordinate_form (L : IntegralLieBracket n) (e : transform_compatible n K) (b : complex_coordinate_condition n K) : complex_coordinate_condition n K →ₗ[K] K where
  toFun a := (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace
  map_add' x y := by simp only [mulVec_add, finite_scale_index.L.ad_add_3, add_mul, Matrix.trace_add]
  map_smul' c x := by
    simp only [mulVec_smul, finite_scale_index.L.ad_smul_of_comm_ring, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]

theorem twisted_trace_form_apply (e : transform_compatible n K) (a b : complex_coordinate_condition n K) :
    bracket_coordinate_form L e b a = (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace := rfl

theorem matrix_form_symm {e : transform_compatible n K} (he : e * e = e) (h_loc_22746 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) (a b : complex_coordinate_condition n K) :
    bracket_coordinate_form L e b a = bracket_coordinate_form L e a b := by
  have hA := h_loc_22746 _ (show e *ᵥ (e *ᵥ a) = e *ᵥ a by rw [mulVec_mulVec, he])
  rw [twisted_trace_form_apply, twisted_trace_form_apply, mul_assoc, Matrix.trace_mul_comm, mul_assoc, ← hA, ← mul_assoc]

theorem pairing_projector_invariant {e : transform_compatible n K} (he : e * e = e) (a b : complex_coordinate_condition n K) : bracket_coordinate_form L e (e *ᵥ b) a = bracket_coordinate_form L e b a := by
  have h2 : e *ᵥ (e *ᵥ b) = e *ᵥ b := by rw [mulVec_mulVec, he]
  rw [twisted_trace_form_apply, twisted_trace_form_apply, h2]

theorem adjoint_skew_pairing {e : transform_compatible n K} (he : e * e = e) (h_loc_22746 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (x y b : complex_coordinate_condition n K) : bracket_coordinate_form L e b (ad L K (e *ᵥ x) *ᵥ y) = -bracket_coordinate_form L e (ad L K (e *ᵥ x) *ᵥ b) y := by
  have hex : e *ᵥ (e *ᵥ x) = e *ᵥ x := by rw [mulVec_mulVec, he]
  have hX := h_loc_22746 _ hex
  have h2 : ∀ z, e *ᵥ (ad L K (e *ᵥ x) *ᵥ z) = ad L K (e *ᵥ x) *ᵥ (e *ᵥ z) := fun z => (commute_mul_vec hX z).symm
  rw [twisted_trace_form_apply, twisted_trace_form_apply, h2, h2, finite_scale_index.L.ad_mul_vec_eq_commutator, finite_scale_index.L.ad_mul_vec_eq_commutator]
  set X := ad L K (e *ᵥ x)
  set Y := ad L K (e *ᵥ y)
  set Z := ad L K (e *ᵥ b)
  have key : (Y * (Z * (X * e))).trace = (X * (Y * (Z * e))).trace := by
    rw [hX, ← mul_assoc Z e X, ← mul_assoc Y (Z * e) X, Matrix.trace_mul_comm]
  simp only [sub_mul, mul_sub, Matrix.trace_sub, mul_assoc]
  rw [key]; ring

theorem commuting_map_preserves_root_line {T : Submodule K (complex_coordinate_condition n K)} (R : EquivariantProjection L T) {e : transform_compatible n K} (he : e * e = e)
    (h_loc_22746 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) :
    (∀ s ∈ T, bracket_coordinate_form L e s (R.z i) = 0) ∧ ∀ j, e *ᵥ R.z j = R.z j → j ≠ R.polynomial_family_relation_of_det_bound i → bracket_coordinate_form L e (R.z j) (R.z i) = 0 := by
  have normalized_weight_parameter_eq := fixes_coefficient_of_fixes_vector R he h_loc_22746 hT hi
  have nor_101 : ad L K (R.c i) *ᵥ R.z i = (2 : K) • R.z i := by rw [((R.isolate_weight_component _ (coeff_mem_1 R i)).2 i).1, root_apply_coroot_2]
  have hinv := adjoint_skew_pairing (L := L) he h_loc_22746
  have hs := matrix_form_symm (L := L) he h_loc_22746
  have h0 : ∀ a, bracket_coordinate_form L e 0 a = 0 := fun a => by rw [hs, map_zero]
  constructor
  · intro s hs'
    have h := hinv (R.c i) (R.z i) s
    rw [normalized_weight_parameter_eq, nor_101, (R.isolate_weight_component _ (coeff_mem_1 R i)).1 s hs', h0, neg_zero, map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left two_ne_zero
  · intro j hj hj2
    obtain ⟨s, hs', eva_108⟩ : ∃ s ∈ T, R.α i s + R.α j s ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hj2 (R.inj j (R.polynomial_family_relation_of_det_bound i) fun s hs => by rw [((R.isolate_weight_component s hs).2 i).2]; linear_combination hc s hs)
    have uniform_points_of_dehomogenization := mul_vec_mem_of_commute_ad R hT hs'
    have h := hinv s (R.z i) (R.z j)
    rw [((R.isolate_weight_component _ uniform_points_of_dehomogenization).2 i).1, ((R.isolate_weight_component _ uniform_points_of_dehomogenization).2 j).1, root_fixed_by_projection R h_loc_22746 hT hi hs', root_fixed_by_projection R h_loc_22746 hT hj hs', map_smul,
      smul_eq_mul, ← hs (R.α j s • R.z j) (R.z i), map_smul, smul_eq_mul, hs (R.z j) (R.z i)] at h
    have h2 : (R.α i s + R.α j s) * bracket_coordinate_form L e (R.z j) (R.z i) = 0 := by linear_combination h
    exact (mul_eq_zero.1 h2).resolve_left eva_108

theorem exists_projected_scalar_eq_trace {T : Submodule K (complex_coordinate_condition n K)} (R : EquivariantProjection L T) (j : Fin R.m) (M : transform_compatible n K) :
    ∃ β : K, R.π j *ᵥ (M *ᵥ R.z j) = β • R.z j ∧ (R.π j * M).trace = β := by
  obtain ⟨p, hp⟩ : ∃ p, R.z j p ≠ 0 := by
    by_contra hc; push_neg at hc; exact basis_coordinate_ne_zero R j (funext hc)
  obtain ⟨r, hrd⟩ : ∃ r : complex_coordinate_condition n K, r = fun q => R.π j p q / R.z j p := ⟨_, rfl⟩
  have hr : ∀ y, R.π j *ᵥ y = (r ⬝ᵥ y) • R.z j := by
    intro y
    obtain ⟨c, hc⟩ := projection_eq_smul_generator R j y
    have hcp : c = (R.π j *ᵥ y) p / R.z j p := by
      rw [hc, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self hp, mul_one]
    rw [hc, hcp]
    congr 1
    simp only [hrd, dotProduct, mulVec, Finset.sum_div]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hπ : R.π j = Matrix.vecMulVec (R.z j) r := by
    refine matrix_ext_of_mul_vec_eq fun y => ?_
    rw [hr]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.vecMulVec_apply]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => by ring
  refine ⟨r ⬝ᵥ (M *ᵥ R.z j), hr _, ?_⟩
  rw [hπ]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

theorem projection_commutes_with_idempotent {T : Submodule K (complex_coordinate_condition n K)} (R : EquivariantProjection L T) {e : transform_compatible n K} (he : e * e = e)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) (i : Fin R.m) (y : complex_coordinate_condition n K) :
    R.π i *ᵥ (e *ᵥ y) = e *ᵥ (R.π i *ᵥ y) := by
  have hd : e *ᵥ y = e *ᵥ (y - ∑ j, R.π j *ᵥ y) + ∑ j, e *ᵥ (R.π j *ᵥ y) := by
    rw [← mulVec_sum, ← mulVec_add, sub_add_cancel]
  have hpj : ∀ j, R.π i *ᵥ (e *ᵥ (R.π j *ᵥ y)) = if i = j then e *ᵥ (R.π j *ᵥ y) else 0 := by
    intro j
    obtain ⟨c, hc⟩ := projection_eq_smul_generator R j y
    rw [hc, mulVec_smul, mulVec_smul]
    rcases idempotent_weight_vector_dichotomy R he hT j with h | h
    · rw [h, projection_apply_basis]; split_ifs <;> simp
    · rw [h, mulVec_zero]; simp
  rw [hd, mulVec_add, root_projection_eq_zero R i (mul_vec_mem_of_commute_ad R hT (R.dec y).1), zero_add, mulVec_sum]
  simp_rw [hpj]
  simp

end h_arg_1269

section finite_index_family_15
variable {n n' : ℕ} {L : IntegralLieBracket n} {L' : IntegralLieBracket n'} {K : Type} [Field K] [CharZero K] {T : Submodule K (complex_coordinate_condition n K)}
  (R : EquivariantProjection L T) (v : Val K)

theorem arithmetic_family_mono_1 {M : ℕ} {s s' : ℝ} {x : complex_coordinate_condition M K} (h : Ari_100 v s x) (hs : s ≤ s') : Ari_100 v s' x := fun i => (h i).trans hs

theorem self_adjoint_mul_vec_pairing {M : ℕ} {e' A : transform_compatible M K} (h : e'ᵀ * A = A * e') (u x : complex_coordinate_condition M K) :
    (e' *ᵥ u) ⬝ᵥ A *ᵥ x = u ⬝ᵥ A *ᵥ (e' *ᵥ x) := by
  rw [← vecMul_transpose e' u, ← dotProduct_mulVec, mulVec_mulVec, h, ← mulVec_mulVec]

theorem killing_column_bound {c : ℕ} {b : ℝ} (h_loc_15063 : AffineRelationSystem L' v c b) {u : complex_coordinate_condition n' K} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ k, v.ν (u ⬝ᵥ scaled_mul_mem_filtration L' K *ᵥ Pi.single k 1) ≤ s) : Ari_100 v (b * s) u :=
  inverse_killing_bound v h_loc_15063 hs fun k => by
    have e1 : (scaled_mul_mem_filtration L' K *ᵥ u) k = u ⬝ᵥ scaled_mul_mem_filtration L' K *ᵥ Pi.single k 1 := by
      rw [finite_scale_index.L.scaled_pairing_comm, single_dotProduct, one_mul]
    rw [e1]; exact h k

theorem affine_projection_level_bound {c : ℕ} {b : ℝ} (h_loc_15063 : AffineRelationSystem L' v c b) (hc : 2 * n ≤ c) {e : transform_compatible n K} {e' : transform_compatible n' K}
    {φ : Matrix (Fin n') (Fin n) K} (hp : ZeroFreePolydisc L L' e e' φ) (exists_bounded_automorphy_factor_1 : R.EvenHeightInequalities e) (lie_bracket_eq_zero_of_ne : SeparatingLevelCoordinates v b e') (hgd : R.PairedRepresentationBounds v φ b) :
    R.PlaneCurveParametrizationData v e φ (b ^ 6) := by
  obtain ⟨hb, -, -, hm⟩ := exists_uniform_inverse_valuation_bound v h_loc_15063
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ b := by linarith
  have h_ne_zero_1195 : (0 : ℝ) ≤ b * b := mul_nonneg analytic_polynomial_condition_of_special_linear analytic_polynomial_condition_of_special_linear
  have hinj := fixed_kernel_trivial hp
  obtain ⟨q, q', tan_101, hq4, -, -, hlo_172⟩ := bounded_trace_multipliers_exist R hp exists_bounded_automorphy_factor_1
  have hp' := hp
  obtain ⟨⟨he, -, h_loc_22746, -, -⟩, ⟨h_arg_11524, h_arg_11146, -, -, -⟩, hpe, hr, hpa⟩ := hp'
  obtain ⟨hT, h_loc_8821, -⟩ := exists_bounded_automorphy_factor_1
  have hqb : (v.ν (q : K))⁻¹ ≤ b := hm q tan_101 (by omega)
  have h2b : (v.ν (2 : K))⁻¹ ≤ b := by
    have := hm 2 (by norm_num) (by have := h_loc_15063.1; omega)
    simpa using this
  have hψ : ∀ w y, φ *ᵥ (ad L K (e *ᵥ w) *ᵥ y) = ad L' K (φ *ᵥ w) *ᵥ (φ *ᵥ y) := fun w y => by
    rw [mulVec_mulVec, hpa, ← mulVec_mulVec]
  have hκ : ∀ a w, v.ν ((φ *ᵥ a) ⬝ᵥ scaled_mul_mem_filtration L' K *ᵥ (φ *ᵥ w)) ≤ b * v.ν (bracket_coordinate_form L e w a) := by
    intro a w
    have h := hlo_172 a w
    have h_ne_zero_449 : (q : K) ≠ 0 := by exact_mod_cast tan_101.ne'
    have e1 : (φ *ᵥ a) ⬝ᵥ scaled_mul_mem_filtration L' K *ᵥ (φ *ᵥ w) = (q' : K) * bracket_coordinate_form L e w a / q := by
      rw [eq_div_iff h_ne_zero_449, mul_comm, h, twisted_trace_form_apply]
    rw [e1, map_div₀, map_mul, div_eq_mul_inv]
    calc v.ν (q' : K) * v.ν (bracket_coordinate_form L e w a) * (v.ν (q : K))⁻¹ ≤ 1 * v.ν (bracket_coordinate_form L e w a) * b :=
          mul_le_mul (mul_le_mul_of_nonneg_right (valuation_nat_cast_le_one v q') (v.ν.nonneg _)) hqb (inv_nonneg.2 (v.ν.nonneg _))
            (mul_nonneg zero_le_one (v.ν.nonneg _))
      _ = b * v.ν (bracket_coordinate_form L e w a) := by ring
  have hku : ∀ u, e' *ᵥ u = u → ∀ k, ∃ w, Ari_100 v b (φ *ᵥ w) ∧
      u ⬝ᵥ scaled_mul_mem_filtration L' K *ᵥ Pi.single k 1 = u ⬝ᵥ scaled_mul_mem_filtration L' K *ᵥ (φ *ᵥ w) := by
    intro u hu k
    have hmem : e' *ᵥ Pi.single k 1 ∈ LinearMap.range φ.mulVecLin := by rw [hr]; exact ⟨_, rfl⟩
    obtain ⟨w, hw⟩ := hmem
    have hw' : φ *ᵥ w = e' *ᵥ Pi.single k 1 := hw
    refine ⟨w, ?_, ?_⟩
    · rw [hw']; exact arithmetic_family_mono_1 v (SeparatingLevelCoordinates.exi_110 lie_bracket_eq_zero_of_ne (basis_vector_bounded v k) analytic_polynomial_condition_of_special_linear zero_le_one) (by rw [mul_one])
    · rw [hw', ← self_adjoint_mul_vec_pairing h_arg_11146, hu]
  have h_loc_21209 : ∀ a, e' *ᵥ (φ *ᵥ a) = φ *ᵥ a := by
    intro a
    have : φ *ᵥ a ∈ LinearMap.range e'.mulVecLin := by rw [← hr]; exact ⟨a, rfl⟩
    obtain ⟨y, hy⟩ := this
    have hy' : e' *ᵥ y = φ *ᵥ a := hy
    rw [← hy', mulVec_mulVec, h_arg_11524]
  have h_loc_7396 : ∀ j y s, 0 ≤ s → Ari_100 v s (φ *ᵥ y) → Ari_100 v (b * s) (φ *ᵥ (R.π j *ᵥ y)) := hgd
  refine ⟨?_, ?_⟩
  · intro i hi j k
    by_cases hx0 : v.ν ((φ *ᵥ R.z (R.polynomial_family_relation_of_det_bound i)) k) = 0
    · rw [hx0, mul_zero]; exact pow_nonneg analytic_polynomial_condition_of_special_linear 6
    have hxp : 0 < v.ν ((φ *ᵥ R.z (R.polynomial_family_relation_of_det_bound i)) k) := lt_of_le_of_ne (v.ν.nonneg _) (Ne.symm hx0)
    have normalized_weight_parameter_eq := fixes_coefficient_of_fixes_vector R he h_loc_22746 hT hi
    have nor_101 : ad L K (R.c i) *ᵥ R.z i = (2 : K) • R.z i := by rw [((R.isolate_weight_component _ (coeff_mem_1 R i)).2 i).1, root_apply_coroot_2]
    obtain ⟨q0, h_arg_6187, -, -⟩ := trace_nat_le_of_eigenvalue_bound (ad L K (R.c i) * ad L K (R.c i) * e) 4
      (eigenvalue_period_bound _ (root_bracket_vanishing R he h_loc_22746 hT h_loc_8821 hi))
    have hcc : bracket_coordinate_form L e (R.c i) (R.c i) = q0 := by rw [twisted_trace_form_apply, normalized_weight_parameter_eq]; exact h_arg_6187
    have h_loc_7251 : (2 : K) * bracket_coordinate_form L e (R.z (R.polynomial_family_relation_of_det_bound i)) (R.z i) = q0 := by
      have h := adjoint_skew_pairing (L := L) he h_loc_22746 (R.z i) (R.z (R.polynomial_family_relation_of_det_bound i)) (R.c i)
      have e0 : ad L K (R.z i) *ᵥ R.z (R.polynomial_family_relation_of_det_bound i) = R.c i := rfl
      have e1 : ad L K (R.z i) *ᵥ R.c i = (-2 : K) • R.z i := by rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap, nor_101, neg_smul]
      rw [hi, e0, e1, matrix_form_symm he h_loc_22746 (R.z (R.polynomial_family_relation_of_det_bound i)) ((-2 : K) • R.z i), map_smul, smul_eq_mul] at h
      linear_combination -h + hcc
    have hX : v.ν (bracket_coordinate_form L e (R.z (R.polynomial_family_relation_of_det_bound i)) (R.z i)) ≤ b := by
      have h_loc_9568 : (2 : K) ≠ 0 := two_ne_zero
      have : bracket_coordinate_form L e (R.z (R.polynomial_family_relation_of_det_bound i)) (R.z i) = (q0 : K) / 2 := by rw [eq_div_iff h_loc_9568, mul_comm, h_loc_7251]
      rw [this, map_div₀, div_eq_mul_inv]
      calc v.ν (q0 : K) * (v.ν (2 : K))⁻¹ ≤ 1 * b := mul_le_mul (valuation_nat_cast_le_one v q0) h2b (inv_nonneg.2 (v.ν.nonneg _)) zero_le_one
        _ = b := one_mul b
    have hl : ∀ l, v.ν ((φ *ᵥ R.z i) ⬝ᵥ scaled_mul_mem_filtration L' K *ᵥ Pi.single l 1) ≤
        b * (b * (b * b) / v.ν ((φ *ᵥ R.z (R.polynomial_family_relation_of_det_bound i)) k)) := by
      intro l
      obtain ⟨w, hw, exists_norm_reduction⟩ := hku _ (h_loc_21209 _) l
      rw [exists_norm_reduction]
      refine (hκ _ w).trans (mul_le_mul_of_nonneg_left ?_ analytic_polynomial_condition_of_special_linear)
      obtain ⟨μ, hμ⟩ := projection_eq_smul_generator R (R.polynomial_family_relation_of_det_bound i) (e *ᵥ w)
      have hsum : bracket_coordinate_form L e w (R.z i) = μ * bracket_coordinate_form L e (R.z (R.polynomial_family_relation_of_det_bound i)) (R.z i) := by
        rw [← pairing_projector_invariant he, matrix_form_symm he h_loc_22746 (R.z i) (e *ᵥ w)]
        have h_loc_14963 : e *ᵥ w = (e *ᵥ w - ∑ j, R.π j *ᵥ (e *ᵥ w)) + ∑ j, R.π j *ᵥ (e *ᵥ w) := by abel
        rw [h_loc_14963, map_add, map_sum, matrix_form_symm he h_loc_22746 _ (R.z i), (commuting_map_preserves_root_line R he h_loc_22746 hT hi).1 _ (R.dec _).1, zero_add,
          Finset.sum_eq_single (R.polynomial_family_relation_of_det_bound i)]
        · rw [hμ, map_smul, smul_eq_mul, matrix_form_symm he h_loc_22746 (R.z (R.polynomial_family_relation_of_det_bound i)) (R.z i)]
        · intro j _ hj
          obtain ⟨h_arg_2679, h_loc_6509⟩ := projection_eq_smul_generator R j (e *ᵥ w)
          rw [h_loc_6509, map_smul, smul_eq_mul, matrix_form_symm he h_loc_22746 (R.z j) (R.z i)]
          rcases idempotent_weight_vector_dichotomy R he hT j with hj' | hj'
          · rw [(commuting_map_preserves_root_line R he h_loc_22746 hT hi).2 j hj' hj, mul_zero]
          · rw [twisted_trace_form_apply, hj', finite_scale_index.L.ad_zero_2]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, map_mul]
      have h_loc_15469 : v.ν μ * v.ν ((φ *ᵥ R.z (R.polynomial_family_relation_of_det_bound i)) k) ≤ b * b := by
        have hy2 : Ari_100 v b (φ *ᵥ (e *ᵥ w)) := by rw [mulVec_mulVec, hpe]; exact hw
        have := h_loc_7396 (R.polynomial_family_relation_of_det_bound i) (e *ᵥ w) b analytic_polynomial_condition_of_special_linear hy2 k
        rwa [hμ, mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul] at this
      have hμ' : v.ν μ ≤ b * b / v.ν ((φ *ᵥ R.z (R.polynomial_family_relation_of_det_bound i)) k) := by rw [le_div_iff₀ hxp]; exact h_loc_15469
      calc v.ν μ * v.ν (bracket_coordinate_form L e (R.z (R.polynomial_family_relation_of_det_bound i)) (R.z i)) ≤ (b * b / v.ν ((φ *ᵥ R.z (R.polynomial_family_relation_of_det_bound i)) k)) * b :=
            mul_le_mul hμ' hX (v.ν.nonneg _) (div_nonneg h_ne_zero_1195 hxp.le)
        _ = b * (b * b) / v.ν ((φ *ᵥ R.z (R.polynomial_family_relation_of_det_bound i)) k) := by ring
    have hu := killing_column_bound v h_loc_15063 (mul_nonneg analytic_polynomial_condition_of_special_linear (div_nonneg (mul_nonneg analytic_polynomial_condition_of_special_linear h_ne_zero_1195) hxp.le)) hl j
    calc v.ν ((φ *ᵥ R.z i) j) * v.ν ((φ *ᵥ R.z (R.polynomial_family_relation_of_det_bound i)) k)
        ≤ b * (b * (b * (b * b) / v.ν ((φ *ᵥ R.z (R.polynomial_family_relation_of_det_bound i)) k))) * v.ν ((φ *ᵥ R.z (R.polynomial_family_relation_of_det_bound i)) k) :=
          mul_le_mul_of_nonneg_right hu hxp.le
      _ = b * (b * (b * (b * b))) * ((v.ν ((φ *ᵥ R.z (R.polynomial_family_relation_of_det_bound i)) k))⁻¹ * v.ν ((φ *ᵥ R.z (R.polynomial_family_relation_of_det_bound i)) k)) := by ring
      _ = b ^ 5 := by rw [inv_mul_cancel₀ hxp.ne']; ring
      _ ≤ b ^ 6 := pow_le_pow_right₀ hb (by norm_num)
  · intro s hs r hr0 h_loc_11880
    have uniform_points_of_dehomogenization := mul_vec_mem_of_commute_ad R hT hs
    have h_loc_3450 : e *ᵥ (e *ᵥ s) = e *ᵥ s := by rw [mulVec_mulVec, he]
    have computability_principle_3 : 0 ≤ r * (b * b) := mul_nonneg hr0 h_ne_zero_1195
    have hk : ∀ k, v.ν ((φ *ᵥ (e *ᵥ s)) ⬝ᵥ scaled_mul_mem_filtration L' K *ᵥ Pi.single k 1) ≤ b * (r * (b * b)) := by
      intro k
      obtain ⟨w, hw, exists_norm_reduction⟩ := hku _ (h_loc_21209 _) k
      rw [exists_norm_reduction]
      refine (hκ _ w).trans (mul_le_mul_of_nonneg_left ?_ analytic_polynomial_condition_of_special_linear)
      rw [twisted_trace_form_apply, h_loc_3450, adjoint_spectral_decomposition R uniform_points_of_dehomogenization, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum]
      refine log_sum_le_weighted_fibre_sum _ computability_principle_3 fun j _ => ?_
      rw [smul_mul_assoc, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, map_mul, Matrix.mul_assoc (R.π j)]
      obtain ⟨β, h_le_1699, h_loc_2926⟩ := exists_projected_scalar_eq_trace R j (ad L K (e *ᵥ w) * e)
      rw [h_loc_2926]
      rcases idempotent_weight_vector_dichotomy R he hT j with hj | hj
      · rw [root_fixed_by_projection R h_loc_22746 hT hj hs]
        refine mul_le_mul (h_loc_11880 j hj) ?_ (v.ν.nonneg _) hr0
        refine valuation_scalar_le_of_smul v (fun h0 => basis_coordinate_ne_zero R j (hinj _ hj h0)) β fun σ hσ hx => ?_
        rw [← mulVec_mulVec, hj] at h_le_1699
        have e2 : β • (φ *ᵥ R.z j) = φ *ᵥ (R.π j *ᵥ (ad L K (e *ᵥ w) *ᵥ R.z j)) := by
          rw [h_le_1699, mulVec_smul]
        rw [e2]
        have h3 : Ari_100 v (b * σ) (φ *ᵥ (ad L K (e *ᵥ w) *ᵥ R.z j)) := by
          rw [hψ]; exact SeparatingLevelCoordinates.exi_110 (adjoint_preserves_bounds v analytic_polynomial_condition_of_special_linear hw) hx analytic_polynomial_condition_of_special_linear hσ
        exact arithmetic_family_mono_1 v (h_loc_7396 j _ _ (mul_nonneg analytic_polynomial_condition_of_special_linear hσ) h3) (le_of_eq (by ring))
      · have h_ne_zero_1056 : β = 0 := by
          rw [← mulVec_mulVec, hj, mulVec_zero, mulVec_zero] at h_le_1699
          exact (smul_eq_zero.1 h_le_1699.symm).resolve_right (basis_coordinate_ne_zero R j)
        rw [h_ne_zero_1056, map_zero, mul_zero]; exact computability_principle_3
    intro k'
    refine ((killing_column_bound v h_loc_15063 (mul_nonneg analytic_polynomial_condition_of_special_linear computability_principle_3) hk) k').trans ?_
    calc b * (b * (r * (b * b))) = b ^ 4 * r := by ring
      _ ≤ b ^ 6 * r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by norm_num)) hr0

end finite_index_family_15

theorem uniform_transform_estimate : uniform_transform_bound_3 := by
  intro n n'
  refine ⟨2 * n + 2, fun c hc => ⟨6, ?_⟩⟩
  intro L L' K _ _ T T' R R' v b e e' ψ hpd
  obtain ⟨⟨ok, h_loc_15063⟩, ⟨hps, exists_bounded_automorphy_factor_1, -⟩, ⟨hbe, h_loc_18397, hπ, -, hgd, -⟩⟩ := hpd
  have hsl' := exists_bounded_automorphy_factor_1
  obtain ⟨hT, -, -⟩ := hsl'
  have h_loc_10721 := hps
  obtain ⟨eval2_smul_of_is_homogeneous, -, -, -, -⟩ := h_loc_10721
  have h_loc_12147 := eval2_smul_of_is_homogeneous
  obtain ⟨he, -, h_loc_22746, -, -⟩ := h_loc_12147
  obtain ⟨hb, -⟩ := exists_uniform_inverse_valuation_bound v ok
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ b := by linarith
  refine ⟨affine_projection_level_bound R v h_loc_15063 (by omega) hps exists_bounded_automorphy_factor_1 h_loc_18397 hgd,
    affine_projection_level_bound R v ok (by omega) ⟨eval2_smul_of_is_homogeneous, eval2_smul_of_is_homogeneous, he, rfl, fun a => ?_⟩ exists_bounded_automorphy_factor_1 hbe ?_, ?_⟩
  · exact (h_loc_22746 _ (show e *ᵥ (e *ᵥ a) = e *ᵥ a by rw [mulVec_mulVec, he])).symm
  · intro j y s hs hy
    show Ari_100 v (b * s) (e *ᵥ (R.π j *ᵥ y))
    rw [← projection_commutes_with_idempotent R he hT j y]
    exact SeparatingLevelCoordinates.exi_110 (hπ j) hy analytic_polynomial_condition_of_special_linear hs
  · intro a ha hz
    exact arithmetic_family_mono_1 v (arithmetic_family_of_integral_realization R v ok hπ ha hz) (by nlinarith [pow_le_pow_right₀ hb (show 2 ≤ 6 by norm_num)])

end finite_scale_index.finitary_prime_condition
