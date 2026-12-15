import Mathlib
import P.PadicComplexValuation_M55511

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition
open Matrix

section h_arg_13911
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] {T : Submodule K (complex_coordinate_condition n K)} (R : EquivariantProjection L T)

theorem root_projection_eq_zero (k : Fin R.m) {s : complex_coordinate_condition n K} (hs : s ∈ T) : R.π k *ᵥ s = 0 := (R.proj_comp_smul_add k).2.2.2 s hs

theorem projection_apply_basis (k j : Fin R.m) : R.π k *ᵥ R.z j = if k = j then R.z j else 0 := by
  split_ifs with h
  · subst h; exact (R.proj_comp_smul_add k).2.1
  · exact (R.proj_comp_smul_add j).2.2.1 k h

theorem projection_eq_smul_generator (k : Fin R.m) (y : complex_coordinate_condition n K) : ∃ c : K, R.π k *ᵥ y = c • R.z k := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 k)
  exact ⟨c, hc.symm⟩

theorem projection_mul_projection_apply (k j : Fin R.m) (y : complex_coordinate_condition n K) :
    R.π k *ᵥ (R.π j *ᵥ y) = if k = j then R.π j *ᵥ y else 0 := by
  obtain ⟨c, hc⟩ := projection_eq_smul_generator R j y
  rw [hc, mulVec_smul, projection_apply_basis]
  split_ifs <;> simp

theorem mem_iff_all_projections_zero (y : complex_coordinate_condition n K) : y ∈ T ↔ ∀ k, R.π k *ᵥ y = 0 := by
  constructor
  · intro hy k; exact root_projection_eq_zero R k hy
  · intro h
    have := (R.dec y).1
    simpa [h] using this

theorem adjoint_mul_vec_eq_weight_sum {s : complex_coordinate_condition n K} (hs : s ∈ T) (y : complex_coordinate_condition n K) :
    ad L K s *ᵥ y = ∑ j, R.α j s • (R.π j *ᵥ y) := by
  have ht := (R.dec y).1
  have e1 : y = (y - ∑ j, R.π j *ᵥ y) + ∑ j, R.π j *ᵥ y := by abel
  conv_lhs => rw [e1]
  rw [mulVec_add, (R.isolate_weight_component s hs).1 _ ht, zero_add, mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨c, hc⟩ := projection_eq_smul_generator R j y
  rw [hc, mulVec_smul, ((R.isolate_weight_component s hs).2 j).1, smul_comm]

theorem projection_ad_eq_weight_smul {s : complex_coordinate_condition n K} (hs : s ∈ T) (k : Fin R.m) (y : complex_coordinate_condition n K) :
    R.π k *ᵥ (ad L K s *ᵥ y) = R.α k s • (R.π k *ᵥ y) := by
  rw [adjoint_mul_vec_eq_weight_sum R hs, mulVec_sum]
  simp_rw [mulVec_smul, projection_mul_projection_apply]
  simp

theorem coeff_mem_1 (i : Fin R.m) : R.c i ∈ T := (R.co i).1
theorem root_apply_coroot_1 (i j : Fin R.m) : R.α j (R.c i) = (R.A i j : K) := ((R.co i).2.2 j).1
theorem basis_coordinate_ne_zero (i : Fin R.m) : R.z i ≠ 0 := (R.proj_comp_smul_add i).1

theorem root_apply_coroot_2 [CharZero K] (i : Fin R.m) : R.α i (R.c i) = 2 := by
  rw [root_apply_coroot_1, (R.co i).2.1]; norm_num

theorem exists_nonzero_root_evaluation [CharZero K] (i : Fin R.m) : ∃ s ∈ T, R.α i s ≠ 0 :=
  ⟨R.c i, coeff_mem_1 R i, by rw [root_apply_coroot_2]; norm_num⟩

theorem exists_weight_ne (i j : Fin R.m) (h : i ≠ j) : ∃ s ∈ T, R.α i s ≠ R.α j s := by
  by_contra hc
  push_neg at hc
  exact h (R.inj i j hc)

theorem eq_smul_of_root_vector [CharZero K] (i : Fin R.m) {y : complex_coordinate_condition n K} (hy : ∀ s ∈ T, ad L K s *ᵥ y = R.α i s • y) :
    ∃ c : K, y = c • R.z i := by
  have hk : ∀ k, k ≠ i → R.π k *ᵥ y = 0 := by
    intro k hk
    obtain ⟨s, hs, eva_108⟩ := exists_weight_ne R k i hk
    have h1 := projection_ad_eq_weight_smul R hs k y
    rw [hy s hs, mulVec_smul] at h1
    have : (R.α i s - R.α k s) • (R.π k *ᵥ y) = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h).symm eva_108
    · exact h
  obtain ⟨c, hc⟩ := projection_eq_smul_generator R i y
  refine ⟨c, ?_⟩
  obtain ⟨s, hs, eva_108⟩ := exists_nonzero_root_evaluation R i
  have e1 := hy s hs
  have e2 : ad L K s *ᵥ y = R.α i s • (R.π i *ᵥ y) := by
    rw [adjoint_mul_vec_eq_weight_sum R hs, Finset.sum_eq_single i (fun k _ hki => by rw [hk k hki, smul_zero])
      (fun h => absurd (Finset.mem_univ i) h)]
  have : R.α i s • (y - R.π i *ᵥ y) = 0 := by rw [smul_sub, ← e1, ← e2, sub_self]
  rcases smul_eq_zero.1 this with h | h
  · exact absurd h eva_108
  · rw [← hc]; exact sub_eq_zero.1 h

theorem root_partner_involutive (i : Fin R.m) : R.polynomial_family_relation_of_det_bound (R.polynomial_family_relation_of_det_bound i) = i :=
  R.inj _ _ fun s hs => by rw [((R.isolate_weight_component s hs).2 (R.polynomial_family_relation_of_det_bound i)).2, ((R.isolate_weight_component s hs).2 i).2, neg_neg]

theorem derivation_index_ne_self [CharZero K] (i : Fin R.m) : R.polynomial_family_relation_of_det_bound i ≠ i := by
  intro h
  obtain ⟨s, hs, eva_108⟩ := exists_nonzero_root_evaluation R i
  have := ((R.isolate_weight_component s hs).2 i).2
  rw [h] at this
  exact eva_108 (by linear_combination this / 2)

end h_arg_13911

section h_arg_3477
variable {K : Type} [Field K] {N : ℕ}

theorem smul_matrix_mul_vec {M : ℕ} (c : K) (A : transform_compatible M K) (x : complex_coordinate_condition M K) : (c • A) *ᵥ x = c • (A *ᵥ x) := by
  ext i; simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem matrix_ext_of_mul_vec_eq {M : ℕ} {A B : transform_compatible M K} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun y => by simp only [Matrix.toLin'_apply, h])

theorem matrix_ext_of_mul_vec {M M' : ℕ} {A B : Matrix (Fin M') (Fin M) K} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun y => by simp only [Matrix.toLin'_apply, h])

theorem commute_mul_vec {M : ℕ} {A e : transform_compatible M K} (h : A * e = e * A) (y : complex_coordinate_condition M K) : A *ᵥ (e *ᵥ y) = e *ᵥ (A *ᵥ y) := by
  rw [mulVec_mulVec, h, ← mulVec_mulVec]

theorem zero_weight_raising_lowering_identity [CharZero K] {H E F : transform_compatible N K} (hef : E * F - F * E = H) (h_le_7198 : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : complex_coordinate_condition N K} (wed_100 : H *ᵥ v = 0) (h1 : E *ᵥ (E *ᵥ v) = 0)
    (h2 : F *ᵥ (F *ᵥ v) = 0) (h3 : F *ᵥ (F *ᵥ (E *ᵥ v)) = 0) : E *ᵥ v = 0 := by
  have A : ∀ x, E *ᵥ (F *ᵥ x) = F *ᵥ (E *ᵥ x) + H *ᵥ x := fun x => by
    have := congrArg (fun M => M *ᵥ x) hef
    simp only [sub_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_iff_eq_add'.1 this
  have B : ∀ x, H *ᵥ (E *ᵥ x) = E *ᵥ (H *ᵥ x) + (2 : K) • (E *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) h_le_7198
    simp only [sub_mulVec, ← mulVec_mulVec, smul_matrix_mul_vec] at this
    exact sub_eq_iff_eq_add'.1 this
  have C : ∀ x, H *ᵥ (F *ᵥ x) = F *ᵥ (H *ᵥ x) + (-2 : K) • (F *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) hhf
    simp only [sub_mulVec, ← mulVec_mulVec, smul_matrix_mul_vec] at this
    exact sub_eq_iff_eq_add'.1 this
  have hu : H *ᵥ (F *ᵥ v) = (-2 : K) • (F *ᵥ v) := by rw [C, wed_100, mulVec_zero, zero_add]
  have h_loc_4252 : F *ᵥ (E *ᵥ v) = E *ᵥ (F *ᵥ v) := by rw [A v, wed_100, add_zero]
  have A' := A (F *ᵥ v)
  rw [h2, mulVec_zero, hu] at A'
  have h_loc_7367 : F *ᵥ (F *ᵥ (E *ᵥ v)) = (2 : K) • (F *ᵥ v) := by
    rw [h_loc_4252, eq_sub_of_add_eq A'.symm]; simp
  have hu0 : F *ᵥ v = 0 := by
    rw [h3] at h_loc_7367
    exact (smul_eq_zero.1 h_loc_7367.symm).resolve_left two_ne_zero
  have h_loc_12465 : F *ᵥ (E *ᵥ v) = 0 := by rw [h_loc_4252, hu0, mulVec_zero]
  have h_loc_4279 : H *ᵥ (E *ᵥ v) = (2 : K) • (E *ᵥ v) := by rw [B, wed_100, mulVec_zero, zero_add]
  have A2 := A (E *ᵥ v)
  rw [h_loc_12465, mulVec_zero, h1, mulVec_zero, zero_add, h_loc_4279] at A2
  exact (smul_eq_zero.1 A2.symm).resolve_left two_ne_zero

end h_arg_3477


section h_arg_1352
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] [CharZero K] {T : Submodule K (complex_coordinate_condition n K)} (R : EquivariantProjection L T)

include R in
theorem mul_vec_mem_of_commute_ad {e : transform_compatible n K} (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) {s : complex_coordinate_condition n K} (hs : s ∈ T) :
    e *ᵥ s ∈ T := by
  rw [mem_iff_all_projections_zero R]
  intro k
  have h0 : ad L K (R.c k) *ᵥ (e *ᵥ s) = 0 := by
    rw [commute_mul_vec (hT _ (coeff_mem_1 R k)), (R.isolate_weight_component _ (coeff_mem_1 R k)).1 s hs, mulVec_zero]
  have := projection_ad_eq_weight_smul R (coeff_mem_1 R k) k (e *ᵥ s)
  rw [h0, mulVec_zero, root_apply_coroot_2] at this
  exact (smul_eq_zero.1 this.symm).resolve_left two_ne_zero

theorem idempotent_weight_vector_dichotomy {e : transform_compatible n K} (he : e * e = e) (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) (i : Fin R.m) :
    e *ᵥ R.z i = R.z i ∨ e *ᵥ R.z i = 0 := by
  obtain ⟨c, hc⟩ := eq_smul_of_root_vector R i (y := e *ᵥ R.z i) fun s hs => by
    rw [commute_mul_vec (hT s hs), ((R.isolate_weight_component s hs).2 i).1, mulVec_smul]
  have h2 : e *ᵥ (e *ᵥ R.z i) = e *ᵥ R.z i := by rw [mulVec_mulVec, he]
  rw [hc, mulVec_smul, hc, smul_smul] at h2
  have : (c * c - c) • R.z i = 0 := by rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.1 this with h | h
  · have : c * (c - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h0 | h1
    · right; rw [hc, h0, zero_smul]
    · left; rw [hc, sub_eq_zero.1 h1, one_smul]
  · exact absurd h (basis_coordinate_ne_zero R i)

theorem root_fixed_by_projection {e : transform_compatible n K} (h_loc_22746 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) {s : complex_coordinate_condition n K} (hs : s ∈ T) :
    R.α i (e *ᵥ s) = R.α i s := by
  have uniform_points_of_dehomogenization := mul_vec_mem_of_commute_ad R hT hs
  have h1 : ad L K (e *ᵥ s) *ᵥ R.z i = R.α i s • R.z i := by
    rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap (L := L) (e *ᵥ s) (R.z i), commute_mul_vec (h_loc_22746 _ hi) s, finite_scale_index.L.ad_mul_vec_eq_neg_swap (L := L) (R.z i) s,
      ((R.isolate_weight_component s hs).2 i).1, mulVec_neg, neg_neg, mulVec_smul, hi]
  have h2 := ((R.isolate_weight_component _ uniform_points_of_dehomogenization).2 i).1
  rw [h1] at h2
  have : (R.α i s - R.α i (e *ᵥ s)) • R.z i = 0 := by rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.1 this with h | h
  · exact (sub_eq_zero.1 h).symm
  · exact absurd h (basis_coordinate_ne_zero R i)

theorem fixes_successor_vector {e : transform_compatible n K} (he : e * e = e) (h_loc_22746 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) :
    e *ᵥ R.z (R.polynomial_family_relation_of_det_bound i) = R.z (R.polynomial_family_relation_of_det_bound i) := by
  rcases idempotent_weight_vector_dichotomy R he hT (R.polynomial_family_relation_of_det_bound i) with h | h
  · exact h
  · exfalso
    have h0 : e *ᵥ R.c i = 0 := by
      show e *ᵥ (ad L K (R.z i) *ᵥ R.z (R.polynomial_family_relation_of_det_bound i)) = 0
      rw [← commute_mul_vec (h_loc_22746 _ hi), h, mulVec_zero]
    have := root_fixed_by_projection R h_loc_22746 hT hi (coeff_mem_1 R i)
    rw [h0, map_zero, root_apply_coroot_2] at this
    exact two_ne_zero this.symm

theorem fixes_coefficient_of_fixes_vector {e : transform_compatible n K} (he : e * e = e) (h_loc_22746 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) :
    e *ᵥ R.c i = R.c i := by
  show e *ᵥ (ad L K (R.z i) *ᵥ R.z (R.polynomial_family_relation_of_det_bound i)) = ad L K (R.z i) *ᵥ R.z (R.polynomial_family_relation_of_det_bound i)
  rw [← commute_mul_vec (h_loc_22746 _ hi), fixes_successor_vector R he h_loc_22746 hT hi]

theorem weight_vector_projection_decomposition {β : complex_coordinate_condition n K → K} {y : complex_coordinate_condition n K} (hy : ∀ s ∈ T, ad L K s *ᵥ y = β s • y) {s₀ : complex_coordinate_condition n K}
    (hs₀ : s₀ ∈ T) (hb : β s₀ ≠ 0) :
    y = ∑ k, R.π k *ᵥ y ∧ ∀ k, R.π k *ᵥ y ≠ 0 → ∀ s ∈ T, R.α k s = β s := by
  have hk : ∀ k, R.π k *ᵥ y ≠ 0 → ∀ s ∈ T, R.α k s = β s := by
    intro k hk s hs
    have h1 := projection_ad_eq_weight_smul R hs k y
    rw [hy s hs, mulVec_smul] at h1
    have : (β s - R.α k s) • (R.π k *ᵥ y) = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · exact (sub_eq_zero.1 h).symm
    · exact absurd h hk
  refine ⟨?_, hk⟩
  have e1 := hy s₀ hs₀
  rw [adjoint_mul_vec_eq_weight_sum R hs₀] at e1
  have e2 : ∑ j, R.α j s₀ • (R.π j *ᵥ y) = β s₀ • ∑ j, R.π j *ᵥ y := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : R.π j *ᵥ y = 0
    · rw [h, smul_zero, smul_zero]
    · rw [hk j h s₀ hs₀]
  rw [e2] at e1
  have : β s₀ • (y - ∑ j, R.π j *ᵥ y) = 0 := by rw [smul_sub, e1, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hb)

theorem adjoint_root_commutation_relations (i : Fin R.m) :
    ad L K (R.z i) * ad L K (R.z (R.polynomial_family_relation_of_det_bound i)) - ad L K (R.z (R.polynomial_family_relation_of_det_bound i)) * ad L K (R.z i) = ad L K (R.c i) ∧
    ad L K (R.c i) * ad L K (R.z i) - ad L K (R.z i) * ad L K (R.c i) = (2 : K) • ad L K (R.z i) ∧
    ad L K (R.c i) * ad L K (R.z (R.polynomial_family_relation_of_det_bound i)) - ad L K (R.z (R.polynomial_family_relation_of_det_bound i)) * ad L K (R.c i) = (-2 : K) • ad L K (R.z (R.polynomial_family_relation_of_det_bound i)) := by
  refine ⟨(finite_scale_index.L.ad_mul_vec_eq_commutator _ _).symm, ?_, ?_⟩
  · rw [← finite_scale_index.L.ad_mul_vec_eq_commutator, ((R.isolate_weight_component _ (coeff_mem_1 R i)).2 i).1, root_apply_coroot_2, finite_scale_index.L.ad_smul_of_comm_ring]
  · rw [← finite_scale_index.L.ad_mul_vec_eq_commutator, ((R.isolate_weight_component _ (coeff_mem_1 R i)).2 (R.polynomial_family_relation_of_det_bound i)).1, ((R.isolate_weight_component _ (coeff_mem_1 R i)).2 i).2, root_apply_coroot_2, finite_scale_index.L.ad_smul_of_comm_ring]
    all_goals norm_num

theorem root_bracket_vanishing_criterion {e : transform_compatible n K} (he : e * e = e) (h_loc_22746 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (exists_bounded_automorphy_factor_1 : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.polynomial_family_relation_of_det_bound i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    (i : Fin R.m) (h : ∀ s ∈ T, R.α i (e *ᵥ s) = 0) : ad L K (R.z i) * e = 0 := by
  have hi : e *ᵥ R.z i = 0 := by
    rcases idempotent_weight_vector_dichotomy R he hT i with h1 | h1
    · have := root_fixed_by_projection R h_loc_22746 hT h1 (coeff_mem_1 R i)
      rw [h (R.c i) (coeff_mem_1 R i), root_apply_coroot_2] at this
      exact absurd this.symm two_ne_zero
    · exact h1
  have hz : ∀ j, e *ᵥ R.z j = R.z j → ad L K (R.z i) *ᵥ R.z j = 0 := by
    intro j hj
    have hng := fixes_successor_vector R he h_loc_22746 hT hj
    have hij : i ≠ j := fun h' => basis_coordinate_ne_zero R i (by rw [← h'] at hj; rw [← hj, hi])
    have hinj : i ≠ R.polynomial_family_relation_of_det_bound j := fun h' => basis_coordinate_ne_zero R i (by rw [← h'] at hng; rw [← hng, hi])
    have hcj : R.α i (R.c j) = 0 := by rw [← fixes_coefficient_of_fixes_vector R he h_loc_22746 hT hj]; exact h _ (coeff_mem_1 R j)
    obtain ⟨t1, t2, matrix_submodule_bound_combined⟩ := adjoint_root_commutation_relations R j
    have wed_100 : ad L K (R.c j) *ᵥ R.z i = 0 := by rw [((R.isolate_weight_component _ (coeff_mem_1 R j)).2 i).1, hcj, zero_smul]
    have h1 : ad L K (R.z j) *ᵥ (ad L K (R.z j) *ᵥ R.z i) = 0 := exists_bounded_automorphy_factor_1 j i hj hij hinj
    have h2 : ad L K (R.z (R.polynomial_family_relation_of_det_bound j)) *ᵥ (ad L K (R.z (R.polynomial_family_relation_of_det_bound j)) *ᵥ R.z i) = 0 :=
      exists_bounded_automorphy_factor_1 (R.polynomial_family_relation_of_det_bound j) i hng hinj (by rw [root_partner_involutive]; exact hij)
    set w := ad L K (R.z j) *ᵥ R.z i with hw
    have hwt : ∀ s ∈ T, ad L K s *ᵥ w = (R.α i s + R.α j s) • w := by
      intro s hs
      rw [hw, finite_scale_index.L.exists_section_derivative_matrix, ((R.isolate_weight_component s hs).2 j).1, finite_scale_index.L.ad_smul_of_comm_ring, smul_matrix_mul_vec, ((R.isolate_weight_component s hs).2 i).1, mulVec_smul,
        add_smul]
      abel
    have h3 : ad L K (R.z (R.polynomial_family_relation_of_det_bound j)) *ᵥ (ad L K (R.z (R.polynomial_family_relation_of_det_bound j)) *ᵥ w) = 0 := by
      have hb : R.α i (R.c j) + R.α j (R.c j) ≠ 0 := by rw [hcj, root_apply_coroot_2]; norm_num
      obtain ⟨d1, d2⟩ := weight_vector_projection_decomposition R hwt (coeff_mem_1 R j) hb
      rw [d1, mulVec_sum, mulVec_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : R.π k *ᵥ w = 0
      · rw [hk, mulVec_zero, mulVec_zero]
      · have hak := d2 k hk
        obtain ⟨c, hc⟩ := projection_eq_smul_generator R k w
        have hkj : k ≠ R.polynomial_family_relation_of_det_bound j := by
          intro h'
          have := hak _ (coeff_mem_1 R j)
          rw [h', ((R.isolate_weight_component _ (coeff_mem_1 R j)).2 j).2, hcj, root_apply_coroot_2] at this
          norm_num at this
        have hkj' : k ≠ R.polynomial_family_relation_of_det_bound (R.polynomial_family_relation_of_det_bound j) := by
          rw [root_partner_involutive]
          intro h'
          obtain ⟨s, hs, eva_108⟩ := exists_nonzero_root_evaluation R i
          have := hak s hs
          rw [h'] at this
          exact eva_108 (by linear_combination -this)
        rw [hc, mulVec_smul, mulVec_smul, exists_bounded_automorphy_factor_1 (R.polynomial_family_relation_of_det_bound j) k hng hkj hkj', smul_zero]
    rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap (L := L) (R.z i) (R.z j), zero_weight_raising_lowering_identity t1 t2 matrix_submodule_bound_combined wed_100 h1 h2 h3, neg_zero]
  refine matrix_ext_of_mul_vec_eq fun y => ?_
  rw [← mulVec_mulVec, zero_mulVec]
  have hd : e *ᵥ y = e *ᵥ (y - ∑ j, R.π j *ᵥ y) + ∑ j, e *ᵥ (R.π j *ᵥ y) := by
    rw [← mulVec_sum, ← mulVec_add, sub_add_cancel]
  rw [hd, mulVec_add, mulVec_sum]
  have ht : ad L K (R.z i) *ᵥ (e *ᵥ (y - ∑ j, R.π j *ᵥ y)) = 0 := by
    have hT' := mul_vec_mem_of_commute_ad R hT (R.dec y).1
    rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap, ((R.isolate_weight_component _ hT').2 i).1, h _ (R.dec y).1, zero_smul, neg_zero]
  rw [ht, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨c, hc⟩ := projection_eq_smul_generator R j y
  rw [hc, mulVec_smul, mulVec_smul]
  rcases idempotent_weight_vector_dichotomy R he hT j with hj | hj
  · rw [hj, hz j hj, smul_zero]
  · rw [hj, mulVec_zero, smul_zero]

end h_arg_1352

section h_arg_11936
variable {K : Type} [Field K] [CharZero K] {N : ℕ}

theorem infinite_weight_string_impossible {H : transform_compatible N K} (a : K) (w : ℕ → complex_coordinate_condition N K) (hw : ∀ j, w j ≠ 0) (hH : ∀ j : ℕ, H *ᵥ w j = (a + 2 * j) • w j) :
    False := by
  have hli : LinearIndependent K w := by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' H) (fun j : ℕ => a + 2 * j) ?_ w fun j => ?_
    · intro i j hij
      have : (2 : K) * i = 2 * j := by simpa using hij
      exact_mod_cast (mul_right_injective₀ (two_ne_zero : (2 : K) ≠ 0) this)
    · exact ⟨Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply, hH]), hw j⟩
  have := hli.finite
  exact not_finite ℕ

theorem lowering_operator_power_identity {H E F : transform_compatible N K} (hef : E * F - F * E = H) (h_le_7198 : H * E - E * H = (2 : K) • E)
    {u : complex_coordinate_condition N K} (hu : u ≠ 0) (lam : K) (hH : H *ᵥ u = lam • u) (hF : F *ᵥ u = 0)
    (hl : ∀ j : ℕ, ((j : K) + 1) * (lam + j) ≠ 0) : False := by
  have A : ∀ x, E *ᵥ (F *ᵥ x) = F *ᵥ (E *ᵥ x) + H *ᵥ x := fun x => by
    have := congrArg (fun M => M *ᵥ x) hef
    simp only [sub_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_iff_eq_add'.1 this
  have B : ∀ x, H *ᵥ (E *ᵥ x) = E *ᵥ (H *ᵥ x) + (2 : K) • (E *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) h_le_7198
    simp only [sub_mulVec, ← mulVec_mulVec, smul_matrix_mul_vec] at this
    exact sub_eq_iff_eq_add'.1 this
  let w : ℕ → complex_coordinate_condition N K := fun j => (E ^ j) *ᵥ u
  have h_loc_15792 : ∀ j, w (j + 1) = E *ᵥ w j := fun j => by
    simp only [w]; rw [pow_succ', ← mulVec_mulVec]
  have h_loc_4279 : ∀ j : ℕ, H *ᵥ w j = (lam + 2 * j) • w j := by
    intro j
    induction j with
    | zero => simpa [w] using hH
    | succ j ih =>
      rw [h_loc_15792, B, ih, mulVec_smul, ← add_smul]
      congr 1; push_cast; ring
  have h_loc_4252 : ∀ j : ℕ, F *ᵥ w (j + 1) = (-(((j : K) + 1) * (lam + j))) • w j := by
    intro j
    induction j with
    | zero =>
      rw [h_loc_15792]
      have := A (w 0)
      simp only [w, pow_zero, one_mulVec] at this ⊢
      rw [hF, mulVec_zero] at this
      rw [hH] at this
      have h2 : F *ᵥ (E *ᵥ u) = -(lam • u) := by rw [eq_neg_iff_add_eq_zero, ← this]
      rw [h2]; simp
    | succ j ih =>
      rw [h_loc_15792 (j + 1)]
      have := A (w (j + 1))
      rw [ih, mulVec_smul, ← h_loc_15792 j, h_loc_4279] at this
      have h2 : F *ᵥ (E *ᵥ w (j + 1)) = (-(((j : K) + 1) * (lam + j))) • w (j + 1) - (lam + 2 * ((j + 1 : ℕ) : K)) • w (j + 1) := by
        rw [this]; abel
      rw [h2, ← sub_smul]
      congr 1
      push_cast; ring
  have hnz : ∀ j, w j ≠ 0 := by
    intro j
    induction j with
    | zero => simpa [w] using hu
    | succ j ih =>
      intro h0
      have := h_loc_4252 j
      rw [h0, mulVec_zero] at this
      exact ih ((smul_eq_zero.1 this.symm).resolve_left (neg_ne_zero.2 (hl j)))
  exact infinite_weight_string_impossible lam w hnz h_loc_4279

theorem raising_operator_weight_constraint {H E F : transform_compatible N K} (hef : E * F - F * E = H) (h_le_7198 : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : complex_coordinate_condition N K} (height_cons_one_le_sum : v ≠ 0) (m : ℤ) (wed_100 : H *ᵥ v = (m : K) • v)
    (h1 : E *ᵥ (E *ᵥ v) = 0) (h2 : F *ᵥ (F *ᵥ v) = 0) : m ≤ 1 := by
  have A : ∀ x, E *ᵥ (F *ᵥ x) = F *ᵥ (E *ᵥ x) + H *ᵥ x := fun x => by
    have := congrArg (fun M => M *ᵥ x) hef
    simp only [sub_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_iff_eq_add'.1 this
  have B : ∀ x, H *ᵥ (E *ᵥ x) = E *ᵥ (H *ᵥ x) + (2 : K) • (E *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) h_le_7198
    simp only [sub_mulVec, ← mulVec_mulVec, smul_matrix_mul_vec] at this
    exact sub_eq_iff_eq_add'.1 this
  have C : ∀ x, H *ᵥ (F *ᵥ x) = F *ᵥ (H *ᵥ x) + (-2 : K) • (F *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) hhf
    simp only [sub_mulVec, ← mulVec_mulVec, smul_matrix_mul_vec] at this
    exact sub_eq_iff_eq_add'.1 this
  by_contra hm
  push_neg at hm
  have homogeneous_pred : ∀ (k : ℤ), 1 ≤ k → ∀ j : ℕ, ((j : K) + 1) * ((k : K) + j) ≠ 0 := by
    intro k hk j
    have e1 : ((j : K) + 1) * ((k : K) + j) = (((j + 1 : ℤ) * (k + j) : ℤ) : K) := by push_cast; ring
    rw [e1, Int.cast_ne_zero]
    have : (0 : ℤ) < (j + 1) * (k + j) := by apply mul_pos <;> omega
    exact this.ne'
  have h_loc_19585 : H *ᵥ (F *ᵥ v) = ((m - 2 : ℤ) : K) • (F *ᵥ v) := by
    rw [C, wed_100, mulVec_smul, ← add_smul]; congr 1; push_cast; ring
  by_cases hu : F *ᵥ v = 0
  · exact lowering_operator_power_identity hef h_le_7198 height_cons_one_le_sum (m : K) wed_100 hu (homogeneous_pred m (by omega))
  by_cases thr_100 : 3 ≤ m
  · exact lowering_operator_power_identity hef h_le_7198 hu _ h_loc_19585 h2 (homogeneous_pred (m - 2) (by omega))
  have par_101 : m = 2 := by omega
  subst par_101
  have h_loc_3019 : H *ᵥ (F *ᵥ v) = 0 := by rw [h_loc_19585]; all_goals norm_num
  have h_loc_2137 : F *ᵥ (E *ᵥ (F *ᵥ v)) = 0 := by
    have := A (F *ᵥ v)
    rw [h2, mulVec_zero, h_loc_3019, add_zero] at this
    exact this.symm
  have h_loc_4686 : H *ᵥ (E *ᵥ (F *ᵥ v)) = ((2 : ℤ) : K) • (E *ᵥ (F *ᵥ v)) := by
    rw [B, h_loc_3019, mulVec_zero, zero_add]; all_goals norm_num
  have h_loc_22855 : E *ᵥ (F *ᵥ v) = 0 := by
    by_contra eva_108
    exact lowering_operator_power_identity hef h_le_7198 eva_108 _ h_loc_4686 h_loc_2137 (homogeneous_pred 2 (by norm_num))
  have h_loc_4252 : F *ᵥ (E *ᵥ v) = (-2 : K) • v := by
    have := A v
    rw [h_loc_22855, wed_100] at this
    have h' : F *ᵥ (E *ᵥ v) = -(((2 : ℤ) : K) • v) := by rw [eq_neg_iff_add_eq_zero, ← this]
    rw [h']; all_goals norm_num
  have h_loc_4279 : H *ᵥ (E *ᵥ v) = (4 : K) • (E *ᵥ v) := by
    rw [B, wed_100, mulVec_smul, ← add_smul]; all_goals norm_num
  have h_loc_7885 : E *ᵥ (F *ᵥ (E *ᵥ v)) = (4 : K) • (E *ᵥ v) := by rw [A, h1, mulVec_zero, zero_add, h_loc_4279]
  have h_loc_21891 : H *ᵥ (F *ᵥ (E *ᵥ v)) = (2 : K) • (F *ᵥ (E *ᵥ v)) := by
    rw [C, h_loc_4279, mulVec_smul, ← add_smul]; all_goals norm_num
  have h_loc_6249 : E *ᵥ (F *ᵥ (F *ᵥ (E *ᵥ v))) = (6 : K) • (F *ᵥ (E *ᵥ v)) := by
    rw [A, h_loc_7885, mulVec_smul, h_loc_21891, ← add_smul]; all_goals norm_num
  have h0 : E *ᵥ (F *ᵥ (F *ᵥ (E *ᵥ v))) = 0 := by
    rw [h_loc_4252, mulVec_smul, mulVec_smul, h_loc_22855, smul_zero]
  rw [h0, h_loc_4252, smul_smul] at h_loc_6249
  have := (smul_eq_zero.1 h_loc_6249.symm).resolve_right height_cons_one_le_sum
  norm_num at this

theorem integral_weight_raising_lowering_identity {H E F : transform_compatible N K} (hef : E * F - F * E = H) (h_le_7198 : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : complex_coordinate_condition N K} (height_cons_one_le_sum : v ≠ 0) (m : ℤ) (wed_100 : H *ᵥ v = (m : K) • v)
    (h1 : E *ᵥ (E *ᵥ v) = 0) (h2 : F *ᵥ (F *ᵥ v) = 0) : |m| ≤ 1 := by
  have a1 := raising_operator_weight_constraint hef h_le_7198 hhf height_cons_one_le_sum m wed_100 h1 h2
  have a2 := raising_operator_weight_constraint (H := -H) (E := F) (F := E) (by rw [← hef]; abel)
    (by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, hhf, neg_smul, neg_neg])
    (by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, h_le_7198, neg_smul])
    height_cons_one_le_sum (-m) (by rw [neg_mulVec, wed_100]; push_cast; rw [neg_smul]) h2 h1
  rw [abs_le]; constructor <;> omega

end h_arg_11936

section h_arg_10269
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] [CharZero K] {T : Submodule K (complex_coordinate_condition n K)} (R : EquivariantProjection L T)

theorem ad_vanishes_off_paired_roots {e : transform_compatible n K} (he : e * e = e) (h_loc_22746 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (exists_bounded_automorphy_factor_1 : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.polynomial_family_relation_of_det_bound i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) (j : Fin R.m) (h1 : j ≠ i) (h2 : j ≠ R.polynomial_family_relation_of_det_bound i) : |R.A i j| ≤ 1 := by
  obtain ⟨t1, t2, matrix_submodule_bound_combined⟩ := adjoint_root_commutation_relations R i
  have hng := fixes_successor_vector R he h_loc_22746 hT hi
  refine integral_weight_raising_lowering_identity t1 t2 matrix_submodule_bound_combined (basis_coordinate_ne_zero R j) (R.A i j) ?_ (exists_bounded_automorphy_factor_1 i j hi h1 h2) (exists_bounded_automorphy_factor_1 (R.polynomial_family_relation_of_det_bound i) j hng ?_ ?_)
  · rw [((R.isolate_weight_component _ (coeff_mem_1 R i)).2 j).1, root_apply_coroot_1]
  · exact h2
  · rw [root_partner_involutive]; exact h1

theorem opposite_root_pairing_eq_neg_two (i : Fin R.m) : R.A i (R.polynomial_family_relation_of_det_bound i) = -2 := by
  have h := root_apply_coroot_1 R i (R.polynomial_family_relation_of_det_bound i)
  rw [((R.isolate_weight_component _ (coeff_mem_1 R i)).2 i).2, root_apply_coroot_2] at h
  exact_mod_cast h.symm

theorem cartan_diagonal_eq_two (i : Fin R.m) : R.A i i = 2 := (R.co i).2.1

theorem root_bracket_support_criterion {e : transform_compatible n K} (he : e * e = e) (h_loc_22746 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (exists_bounded_automorphy_factor_1 : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.polynomial_family_relation_of_det_bound i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) : IntegralMatrixRealization L 2 (R.c i) := by
  have hA : ∀ j, R.A i j ∈ Set.Icc (-(2 : ℕ) : ℤ) (2 : ℕ) := by
    intro j
    by_cases h1 : j = i
    · subst h1; rw [cartan_diagonal_eq_two]; norm_num
    by_cases h2 : j = R.polynomial_family_relation_of_det_bound i
    · subst h2; rw [opposite_root_pairing_eq_neg_two]; norm_num
    have := ad_vanishes_off_paired_roots R he h_loc_22746 hT exists_bounded_automorphy_factor_1 hi j h1 h2
    rw [abs_le] at this
    constructor <;> push_cast <;> omega
  rw [IntegralMatrixRealization, eq_top_iff]
  intro y _
  have hy : y = (y - ∑ j, R.π j *ᵥ y) + ∑ j, R.π j *ᵥ y := by abel
  rw [hy]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun j _ => ?_)
  · refine Submodule.mem_iSup_of_mem (0 : ℤ) (Submodule.mem_iSup_of_mem (by norm_num) ?_)
    rw [wt, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, (R.isolate_weight_component _ (coeff_mem_1 R i)).1 _ (R.dec y).1]
    simp
  · refine Submodule.mem_iSup_of_mem (R.A i j) (Submodule.mem_iSup_of_mem (hA j) ?_)
    rw [wt, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
    obtain ⟨c, hc⟩ := projection_eq_smul_generator R j y
    rw [hc, mulVec_smul, ((R.isolate_weight_component _ (coeff_mem_1 R i)).2 j).1, root_apply_coroot_1, smul_comm]

end h_arg_10269

section h_arg_4593
variable {n n' : ℕ} {L : IntegralLieBracket n} {L' : IntegralLieBracket n'} {K : Type} [Field K] [CharZero K]

theorem fixed_kernel_trivial {e : transform_compatible n K} {e' : transform_compatible n' K} {ψ : Matrix (Fin n') (Fin n) K} (hp : ZeroFreePolydisc L L' e e' ψ) :
    ∀ a, e *ᵥ a = a → ψ *ᵥ a = 0 → a = 0 := by
  obtain ⟨⟨he, -, h_loc_22746, -, h_loc_20622⟩, ⟨-, -, -, ⟨a', ha'⟩, -⟩, hpe, hr, hpa⟩ := hp
  let V : Submodule K (complex_coordinate_condition n K) := LinearMap.ker ψ.mulVecLin ⊓ LinearMap.range e.mulVecLin
  have hV : V ≤ LinearMap.range e.mulVecLin := inf_le_right
  have hinv : ∀ a, ∀ y ∈ V, ad L K (e *ᵥ a) *ᵥ y ∈ V := by
    intro a y hy
    obtain ⟨hy1, ⟨y', hy'⟩⟩ := hy
    have h_loc_9324 : ψ *ᵥ y = 0 := hy1
    have h_loc_10606 : e *ᵥ y' = y := hy'
    have h_loc_7203 : e *ᵥ (e *ᵥ a) = e *ᵥ a := by rw [mulVec_mulVec, he]
    refine ⟨?_, ⟨ad L K (e *ᵥ a) *ᵥ y', ?_⟩⟩
    · show ψ *ᵥ (ad L K (e *ᵥ a) *ᵥ y) = 0
      rw [mulVec_mulVec, hpa, ← mulVec_mulVec, h_loc_9324, mulVec_zero]
    · show e *ᵥ (ad L K (e *ᵥ a) *ᵥ y') = ad L K (e *ᵥ a) *ᵥ y
      rw [← commute_mul_vec (h_loc_22746 _ h_loc_7203), h_loc_10606]
  rcases h_loc_20622 V hV hinv with h0 | h1
  · intro a ha h_ne_zero_876
    have : a ∈ V := ⟨h_ne_zero_876, ⟨a, ha⟩⟩
    rw [h0] at this
    exact (Submodule.mem_bot K).1 this
  · exfalso
    have hψ : ψ = 0 := by
      refine matrix_ext_of_mul_vec fun y => ?_
      have : e *ᵥ y ∈ V := by rw [h1]; exact ⟨y, rfl⟩
      have h2 : ψ *ᵥ (e *ᵥ y) = 0 := this.1
      rw [← hpe, ← mulVec_mulVec, h2, zero_mulVec]
    have lie_bracket_eq_zero_of_ne : e' = 0 := by
      refine matrix_ext_of_mul_vec fun y => ?_
      have : e' *ᵥ y ∈ LinearMap.range e'.mulVecLin := ⟨y, rfl⟩
      rw [← hr, hψ] at this
      obtain ⟨x, hx⟩ := this
      have hx' : (0 : Matrix (Fin n') (Fin n) K) *ᵥ x = e' *ᵥ y := hx
      rw [zero_mulVec] at hx'
      rw [← hx', zero_mulVec]
    apply ha'
    rw [lie_bracket_eq_zero_of_ne, zero_mulVec, finite_scale_index.L.ad_zero_2, zero_mul]

end h_arg_4593

section h_arg_5008
variable {K : Type} [Field K] [CharZero K] {N : ℕ}

theorem eigenvalue_raising_pow {H E : transform_compatible N K} (h_le_7198 : H * E - E * H = (2 : K) • E) {v : complex_coordinate_condition N K} {μ : K} (wed_100 : H *ᵥ v = μ • v) :
    ∀ j : ℕ, H *ᵥ ((E ^ j) *ᵥ v) = (μ + 2 * j) • ((E ^ j) *ᵥ v) := by
  have B : ∀ x, H *ᵥ (E *ᵥ x) = E *ᵥ (H *ᵥ x) + (2 : K) • (E *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) h_le_7198
    simp only [sub_mulVec, ← mulVec_mulVec, smul_matrix_mul_vec] at this
    exact sub_eq_iff_eq_add'.1 this
  intro j
  induction j with
  | zero => simpa using wed_100
  | succ j ih =>
    rw [pow_succ', ← mulVec_mulVec, B, ih, mulVec_smul, ← add_smul]
    congr 1; push_cast; ring

theorem lowering_raising_pow_apply {H E F : transform_compatible N K} (hef : E * F - F * E = H) (h_le_7198 : H * E - E * H = (2 : K) • E)
    {u : complex_coordinate_condition N K} (lam : K) (hH : H *ᵥ u = lam • u) (hF : F *ᵥ u = 0) :
    ∀ j : ℕ, F *ᵥ ((E ^ (j + 1)) *ᵥ u) = (-(((j : K) + 1) * (lam + j))) • ((E ^ j) *ᵥ u) := by
  have A : ∀ x, E *ᵥ (F *ᵥ x) = F *ᵥ (E *ᵥ x) + H *ᵥ x := fun x => by
    have := congrArg (fun M => M *ᵥ x) hef
    simp only [sub_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_iff_eq_add'.1 this
  have h_loc_4279 := eigenvalue_raising_pow h_le_7198 hH
  have h_loc_15792 : ∀ j : ℕ, (E ^ (j + 1)) *ᵥ u = E *ᵥ ((E ^ j) *ᵥ u) := fun j => by rw [pow_succ', ← mulVec_mulVec]
  intro j
  induction j with
  | zero =>
    rw [h_loc_15792]
    have := A u
    simp only [pow_zero, one_mulVec] at this ⊢
    rw [hF, mulVec_zero, hH] at this
    have h2 : F *ᵥ (E *ᵥ u) = -(lam • u) := by rw [eq_neg_iff_add_eq_zero, ← this]
    rw [h2]; simp
  | succ j ih =>
    rw [h_loc_15792 (j + 1)]
    have := A ((E ^ (j + 1)) *ᵥ u)
    rw [ih, mulVec_smul, ← h_loc_15792 j, h_loc_4279] at this
    have h2 : F *ᵥ (E *ᵥ ((E ^ (j + 1)) *ᵥ u)) = (-(((j : K) + 1) * (lam + j))) • ((E ^ (j + 1)) *ᵥ u) -
        (lam + 2 * ((j + 1 : ℕ) : K)) • ((E ^ (j + 1)) *ᵥ u) := by
      rw [this]; abel
    rw [h2, ← sub_smul]
    congr 1
    push_cast; ring

theorem highest_weight_vector_exists {H E : transform_compatible N K} (h_le_7198 : H * E - E * H = (2 : K) • E) {v : complex_coordinate_condition N K} (height_cons_one_le_sum : v ≠ 0) (μ : K)
    (wed_100 : H *ᵥ v = μ • v) : ∃ k : ℕ, (E ^ k) *ᵥ v ≠ 0 ∧ E *ᵥ ((E ^ k) *ᵥ v) = 0 := by
  classical
  have hex : ∃ j, (E ^ j) *ᵥ v = 0 := by
    by_contra h
    push_neg at h
    exact infinite_weight_string_impossible μ (fun j => (E ^ j) *ᵥ v) h (eigenvalue_raising_pow h_le_7198 wed_100)
  have hj0 : (E ^ Nat.find hex) *ᵥ v = 0 := Nat.find_spec hex
  have hpos : Nat.find hex ≠ 0 := by
    intro h
    rw [h, pow_zero, one_mulVec] at hj0
    exact height_cons_one_le_sum hj0
  refine ⟨Nat.find hex - 1, Nat.find_min hex (by omega), ?_⟩
  rw [mulVec_mulVec, ← pow_succ', Nat.sub_add_cancel (by omega)]
  exact hj0

theorem weight_is_integral {H E F : transform_compatible N K} (hef : E * F - F * E = H) (h_le_7198 : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : complex_coordinate_condition N K} (height_cons_one_le_sum : v ≠ 0) (μ : K) (wed_100 : H *ᵥ v = μ • v) :
    ∃ k : ℤ, μ = k ∧ k + 1 ≤ N := by
  obtain ⟨k, matrix_comparison_of_local_data, val_151⟩ := highest_weight_vector_exists h_le_7198 height_cons_one_le_sum μ wed_100
  have h_loc_4279 : H *ᵥ ((E ^ k) *ᵥ v) = (μ + 2 * k) • ((E ^ k) *ᵥ v) := eigenvalue_raising_pow h_le_7198 wed_100 k
  have h_loc_16703 : F * E - E * F = -H := by rw [← hef]; abel
  have h_loc_18189 : (-H) * F - F * (-H) = (2 : K) • F := by
    rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, hhf, neg_smul, neg_neg]
  have h_loc_4300 : (-H) *ᵥ ((E ^ k) *ᵥ v) = (-(μ + 2 * k)) • ((E ^ k) *ᵥ v) := by rw [neg_mulVec, h_loc_4279, neg_smul]
  have c2 := lowering_raising_pow_apply h_loc_16703 h_loc_18189 (-(μ + 2 * k)) h_loc_4300 val_151
  obtain ⟨J, h_loc_16021, hJ1⟩ := highest_weight_vector_exists h_loc_18189 matrix_comparison_of_local_data _ h_loc_4300
  have h_loc_3102 : (F ^ (J + 1)) *ᵥ ((E ^ k) *ᵥ v) = 0 := by rw [pow_succ', ← mulVec_mulVec]; exact hJ1
  have hc := c2 J
  rw [h_loc_3102, mulVec_zero] at hc
  have h_loc_16179 : ((J : K) + 1) * (-(μ + 2 * k) + J) = 0 := by
    have := (smul_eq_zero.1 hc.symm).resolve_right h_loc_16021
    linear_combination -this
  have h_loc_8017 : (J : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero J
  have hμ : μ = (J : K) - 2 * k := by
    have := (mul_eq_zero.1 h_loc_16179).resolve_left h_loc_8017
    linear_combination -this
  have hnz : ∀ j : Fin (J + 1), (F ^ (j : ℕ)) *ᵥ ((E ^ k) *ᵥ v) ≠ 0 := by
    intro j h0
    apply h_loc_16021
    have hj : (j : ℕ) ≤ J := Nat.lt_succ_iff.1 j.2
    rw [show J = (J - j) + j by omega, pow_add, ← mulVec_mulVec, h0, mulVec_zero]
  have hli : LinearIndependent K (fun j : Fin (J + 1) => (F ^ (j : ℕ)) *ᵥ ((E ^ k) *ᵥ v)) := by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' (-H))
      (fun j : Fin (J + 1) => -(μ + 2 * k) + 2 * (j : ℕ)) ?_ _ fun j => ?_
    · intro i j hij
      have : (2 : K) * (i : ℕ) = 2 * (j : ℕ) := by simpa using hij
      have := mul_right_injective₀ (two_ne_zero : (2 : K) ≠ 0) this
      exact Fin.ext (by exact_mod_cast this)
    · exact ⟨Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply, eigenvalue_raising_pow h_loc_18189 h_loc_4300]), hnz j⟩
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fin_fun] at hcard
  refine ⟨(J : ℤ) - 2 * k, by rw [hμ]; push_cast; ring, by omega⟩

theorem exists_bounded_integral_weight {H E F : transform_compatible N K} (hef : E * F - F * E = H) (h_le_7198 : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : complex_coordinate_condition N K} (height_cons_one_le_sum : v ≠ 0) (μ : K) (wed_100 : H *ᵥ v = μ • v) :
    ∃ k : ℤ, μ = k ∧ |k| + 1 ≤ N := by
  obtain ⟨k, hk, val_151⟩ := weight_is_integral hef h_le_7198 hhf height_cons_one_le_sum μ wed_100
  obtain ⟨k', hk', h_loc_5511⟩ := weight_is_integral (H := -H) (E := F) (F := E) (by rw [← hef]; abel)
    (by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, hhf, neg_smul, neg_neg])
    (by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, h_le_7198, neg_smul])
    height_cons_one_le_sum (-μ) (by rw [neg_mulVec, wed_100, neg_smul])
  have : k' = -k := by
    have : ((k' : ℤ) : K) = ((-k : ℤ) : K) := by push_cast; rw [← hk', hk]
    exact_mod_cast this
  refine ⟨k, hk, ?_⟩
  rcases abs_cases k with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega

theorem exists_bounded_nat_multiset_sum {F : Type} [Field F] [CharZero F] (D : ℕ) (s : Multiset F) (h : ∀ ρ ∈ s, ∃ t : ℕ, t ≤ D ∧ ρ = t) :
    ∃ q : ℕ, s.sum = q ∧ q ≤ Multiset.card s * D ∧ ((4 : F) ∈ s → 4 ≤ q) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | cons a s ih =>
    obtain ⟨q, hq, h_le_7266, hq4⟩ := ih fun ρ hρ => h ρ (Multiset.mem_cons_of_mem hρ)
    obtain ⟨t, h_loc_6324, rfl⟩ := h a (by simp)
    refine ⟨t + q, by rw [Multiset.sum_cons, hq]; push_cast; ring, ?_, ?_⟩
    · rw [Multiset.card_cons]
      calc t + q ≤ D + Multiset.card s * D := Nat.add_le_add h_loc_6324 h_le_7266
        _ = (Multiset.card s + 1) * D := by ring
    · intro h4
      rcases Multiset.mem_cons.1 h4 with h4 | h4
      · have : t = 4 := by exact_mod_cast h4.symm
        omega
      · have := hq4 h4
        omega

theorem map_mul_vec_7 {F : Type} [Field F] (f : K →+* F) {M : ℕ} (S : transform_compatible M K) (v : complex_coordinate_condition M K) :
    S.map f *ᵥ (f ∘ v) = f ∘ (S *ᵥ v) := by
  funext i; simp [mulVec, dotProduct, map_sum]

theorem trace_nat_le_of_eigenvalue_bound (S : transform_compatible N K) (D : ℕ)
    (hS : ∀ (ρ : AlgebraicClosure K) (v : complex_coordinate_condition N (AlgebraicClosure K)), v ≠ 0 →
      S.map (algebraMap K (AlgebraicClosure K)) *ᵥ v = ρ • v → ∃ t : ℕ, t ≤ D ∧ ρ = t) :
    ∃ q : ℕ, S.trace = q ∧ q ≤ N * D ∧ ((∃ v : complex_coordinate_condition N K, v ≠ 0 ∧ S *ᵥ v = (4 : K) • v) → 4 ≤ q) := by
  classical
  haveI : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  set f := algebraMap K (AlgebraicClosure K)
  set S' := S.map f
  have exi_115 : ∀ ρ : AlgebraicClosure K, S'.charpoly.IsRoot ρ → ∃ v, v ≠ 0 ∧ S' *ᵥ v = ρ • v := by
    intro ρ hρ
    rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hρ
    obtain ⟨v, height_cons_one_le_sum, wed_100⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hρ
    refine ⟨v, height_cons_one_le_sum, ?_⟩
    rw [sub_mulVec, sub_eq_zero] at wed_100
    rw [← wed_100]
    ext i
    simp [Matrix.scalar_apply, mulVec_diagonal]
  have scaled_root_bound : ∀ ρ ∈ S'.charpoly.roots, ∃ t : ℕ, t ≤ D ∧ ρ = t := by
    intro ρ hρ
    obtain ⟨v, height_cons_one_le_sum, wed_100⟩ := exi_115 ρ ((Polynomial.mem_roots (Matrix.charpoly_monic S').ne_zero).1 hρ)
    exact hS ρ v height_cons_one_le_sum wed_100
  obtain ⟨q, hq, h_le_7266, hq4⟩ := exists_bounded_nat_multiset_sum D _ scaled_root_bound
  have hcard : Multiset.card S'.charpoly.roots = N := by
    rw [Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits _), Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have trace_bound_of_entry_bounds : f S.trace = q := by
    rw [← hq, ← Matrix.trace_eq_sum_roots_charpoly]
    simp [S', Matrix.trace, map_sum]
  refine ⟨q, f.injective (by rw [trace_bound_of_entry_bounds, map_natCast]), by rw [← hcard]; exact h_le_7266, ?_⟩
  rintro ⟨v, height_cons_one_le_sum, wed_100⟩
  apply hq4
  have hv' : S' *ᵥ (f ∘ v) = (4 : AlgebraicClosure K) • (f ∘ v) := by
    rw [map_mul_vec_7, wed_100]
    funext i
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_ofNat]
  have eva_108 : f ∘ v ≠ 0 := by
    intro h
    apply height_cons_one_le_sum
    funext i
    have := congrFun h i
    simpa using this
  rw [Polynomial.mem_roots (Matrix.charpoly_monic S').ne_zero, Polynomial.IsRoot, Matrix.eval_charpoly]
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨f ∘ v, eva_108, ?_⟩
  rw [sub_mulVec, hv', sub_eq_zero]
  ext i
  simp [Matrix.scalar_apply, mulVec_diagonal]

theorem map_commutator_relation {F : Type} [Field F] (f : K →+* F) {A B C : transform_compatible N K} (c : K) (h : A * B - B * A = c • C) :
    A.map f * B.map f - B.map f * A.map f = f c • C.map f := by
  ext i j
  have := congrArg (fun M => f (M i j)) h
  simpa [Matrix.mul_apply, map_sum, Matrix.sub_apply, Matrix.smul_apply] using this

theorem map_commutator_2 {F : Type} [Field F] (f : K →+* F) {A B C : transform_compatible N K} (h : A * B - B * A = C) :
    A.map f * B.map f - B.map f * A.map f = C.map f := by
  ext i j
  have := congrArg (fun M => f (M i j)) h
  simpa [Matrix.mul_apply, map_sum, Matrix.sub_apply] using this

theorem weight_bound_of_two_eigenvalue {H E F : transform_compatible N K} (hef : E * F - F * E = H) (h_le_7198 : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) :
    ∃ q : ℕ, (H * H).trace = q ∧ q ≤ N ^ 3 ∧ ((∃ v : complex_coordinate_condition N K, v ≠ 0 ∧ H *ᵥ v = (2 : K) • v) → 4 ≤ q) := by
  classical
  haveI : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  set f := algebraMap K (AlgebraicClosure K)
  have t1 := map_commutator_2 f hef
  have t2 := map_commutator_relation f 2 h_le_7198
  have matrix_submodule_bound_combined := map_commutator_relation f (-2) hhf
  rw [map_ofNat] at t2
  rw [map_neg, map_ofNat] at matrix_submodule_bound_combined
  obtain ⟨q, hq, h_le_7266, hq4⟩ := trace_nat_le_of_eigenvalue_bound (H * H) (N ^ 2) fun ρ v height_cons_one_le_sum wed_100 => by
    obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq ρ (n := 2) (by norm_num)
    rw [Matrix.map_mul, ← mulVec_mulVec] at wed_100
    set finite_feature_condition := H.map f
    have key : ∃ μ : AlgebraicClosure K, (μ = σ ∨ μ = -σ) ∧ ∃ w, w ≠ 0 ∧ finite_feature_condition *ᵥ w = μ • w := by
      by_cases hw : finite_feature_condition *ᵥ v + σ • v = 0
      · refine ⟨-σ, Or.inr rfl, v, height_cons_one_le_sum, ?_⟩
        rw [neg_smul, eq_neg_iff_add_eq_zero]; exact hw
      · refine ⟨σ, Or.inl rfl, _, hw, ?_⟩
        rw [mulVec_add, mulVec_smul, wed_100, ← hσ, smul_add, smul_smul, pow_two, add_comm]
    obtain ⟨μ, hμ, w, hw0, hw⟩ := key
    obtain ⟨k, hk, val_151⟩ := exists_bounded_integral_weight t1 t2 matrix_submodule_bound_combined hw0 μ hw
    refine ⟨k.natAbs ^ 2, ?_, ?_⟩
    · have h0 : (k.natAbs : ℤ) + 1 ≤ N := by rw [Int.natCast_natAbs]; exact val_151
      have : k.natAbs + 1 ≤ N := by exact_mod_cast h0
      calc k.natAbs ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = N ^ 2 := rfl
    · rw [← hσ]
      have : σ ^ 2 = μ ^ 2 := by rcases hμ with h | h <;> rw [h]; ring
      rw [this, hk]
      have h1 : ((k.natAbs : ℕ) : AlgebraicClosure K) = ((|k| : ℤ) : AlgebraicClosure K) := by
        rw [← Int.cast_natCast, Int.natCast_natAbs]
      rw [Nat.cast_pow, h1, ← Int.cast_pow, ← Int.cast_pow, sq_abs]
  refine ⟨q, hq, by calc q ≤ N * N ^ 2 := h_le_7266
      _ = N ^ 3 := by ring, ?_⟩
  rintro ⟨v, height_cons_one_le_sum, wed_100⟩
  exact hq4 ⟨v, height_cons_one_le_sum, by rw [← mulVec_mulVec, wed_100, mulVec_smul, wed_100, smul_smul]; norm_num⟩

end h_arg_5008

section h_arg_14719
variable {n n' : ℕ} {L : IntegralLieBracket n} {L' : IntegralLieBracket n'} {K : Type} [Field K] [CharZero K]

def pullback_lie_pairing (L' : IntegralLieBracket n') (ψ : Matrix (Fin n') (Fin n) K) (a b : complex_coordinate_condition n K) : K :=
  (ψ *ᵥ a) ⬝ᵥ scaled_mul_mem_filtration L' K *ᵥ (ψ *ᵥ b)
def lie_bracket_pairing (L : IntegralLieBracket n) (e : transform_compatible n K) (a b : complex_coordinate_condition n K) : K := (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace
def bracket_transform_coeff (L : IntegralLieBracket n) (L' : IntegralLieBracket n') (e : transform_compatible n K) (ψ : Matrix (Fin n') (Fin n) K) (q q' : ℕ) (a b : complex_coordinate_condition n K) : K :=
  (q : K) * pullback_lie_pairing L' ψ a b - (q' : K) * lie_bracket_pairing L e a b

def killing_linear_form (L : IntegralLieBracket n) (L' : IntegralLieBracket n') (e : transform_compatible n K) (ψ : Matrix (Fin n') (Fin n) K) (q q' : ℕ) (b : complex_coordinate_condition n K) :
    complex_coordinate_condition n K →ₗ[K] K where
  toFun a := bracket_transform_coeff L L' e ψ q q' a b
  map_add' x y := by
    simp only [bracket_transform_coeff, pullback_lie_pairing, lie_bracket_pairing, mulVec_add, add_dotProduct, finite_scale_index.L.ad_add_3, add_mul, Matrix.trace_add]
    ring
  map_smul' c x := by
    simp only [bracket_transform_coeff, pullback_lie_pairing, lie_bracket_pairing, mulVec_smul, smul_dotProduct, finite_scale_index.L.ad_smul_of_comm_ring, smul_mul_assoc, Matrix.trace_smul,
      smul_eq_mul, RingHom.id_apply]
    ring

theorem bracket_transform_swap (e : transform_compatible n K) (ψ : Matrix (Fin n') (Fin n) K) (q q' : ℕ) (a b : complex_coordinate_condition n K) :
    killing_linear_form L L' e ψ q q' b a = bracket_transform_coeff L L' e ψ q q' a b := rfl

theorem bracket_transform_add_left {e : transform_compatible n K} {ψ : Matrix (Fin n') (Fin n) K} (he : e * e = e)
    (h_loc_22746 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hpa : ∀ a, ψ * ad L K (e *ᵥ a) = ad L' K (ψ *ᵥ a) * ψ) (q q' : ℕ) (x y b : complex_coordinate_condition n K) :
    bracket_transform_coeff L L' e ψ q q' (ad L K (e *ᵥ x) *ᵥ y) b = -bracket_transform_coeff L L' e ψ q q' y (ad L K (e *ᵥ x) *ᵥ b) := by
  have h1 : ∀ z, ψ *ᵥ (ad L K (e *ᵥ x) *ᵥ z) = ad L' K (ψ *ᵥ x) *ᵥ (ψ *ᵥ z) := fun z => by
    rw [mulVec_mulVec, hpa, ← mulVec_mulVec]
  have hex : e *ᵥ (e *ᵥ x) = e *ᵥ x := by rw [mulVec_mulVec, he]
  have hX := h_loc_22746 _ hex
  have h2 : ∀ z, e *ᵥ (ad L K (e *ᵥ x) *ᵥ z) = ad L K (e *ᵥ x) *ᵥ (e *ᵥ z) := fun z => (commute_mul_vec hX z).symm
  have ist_101 : pullback_lie_pairing L' ψ (ad L K (e *ᵥ x) *ᵥ y) b = -pullback_lie_pairing L' ψ y (ad L K (e *ᵥ x) *ᵥ b) := by
    simp only [pullback_lie_pairing]
    rw [h1, h1, finite_scale_index.L.ad_skew_adjoint]
  have ite_101 : lie_bracket_pairing L e (ad L K (e *ᵥ x) *ᵥ y) b = -lie_bracket_pairing L e y (ad L K (e *ᵥ x) *ᵥ b) := by
    simp only [lie_bracket_pairing]
    rw [h2, h2, finite_scale_index.L.ad_mul_vec_eq_commutator, finite_scale_index.L.ad_mul_vec_eq_commutator]
    set X := ad L K (e *ᵥ x)
    set Y := ad L K (e *ᵥ y)
    set Z := ad L K (e *ᵥ b)
    have key : (Y * (Z * (X * e))).trace = (X * (Y * (Z * e))).trace := by
      rw [hX, ← mul_assoc Z e X, ← mul_assoc Y (Z * e) X, Matrix.trace_mul_comm]
    simp only [sub_mul, mul_sub, Matrix.trace_sub, mul_assoc]
    rw [key]; ring
  simp only [bracket_transform_coeff]
  rw [ist_101, ite_101]; ring

theorem bracket_transform_coeff_symmetric {e : transform_compatible n K} (ψ : Matrix (Fin n') (Fin n) K) (he : e * e = e)
    (h_loc_22746 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) (q q' : ℕ) (a b : complex_coordinate_condition n K) :
    bracket_transform_coeff L L' e ψ q q' a b = bracket_transform_coeff L L' e ψ q q' b a := by
  have hA := h_loc_22746 _ (show e *ᵥ (e *ᵥ a) = e *ᵥ a by rw [mulVec_mulVec, he])
  have s2 : lie_bracket_pairing L e a b = lie_bracket_pairing L e b a := by
    simp only [lie_bracket_pairing]
    rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc, ← hA, ← mul_assoc]
  have s1 : pullback_lie_pairing L' ψ a b = pullback_lie_pairing L' ψ b a := finite_scale_index.L.scaled_pairing_comm _ _
  simp only [bracket_transform_coeff]; rw [s1, s2]

theorem bracket_coefficient_projection_invariant {e : transform_compatible n K} {ψ : Matrix (Fin n') (Fin n) K} (he : e * e = e) (hpe : ψ * e = ψ) (q q' : ℕ)
    (a b : complex_coordinate_condition n K) : bracket_transform_coeff L L' e ψ q q' (e *ᵥ a) b = bracket_transform_coeff L L' e ψ q q' a b := by
  have h1 : ψ *ᵥ (e *ᵥ a) = ψ *ᵥ a := by rw [mulVec_mulVec, hpe]
  have h2 : e *ᵥ (e *ᵥ a) = e *ᵥ a := by rw [mulVec_mulVec, he]
  simp only [bracket_transform_coeff, pullback_lie_pairing, lie_bracket_pairing]
  rw [h1, h2]

theorem bracket_transform_coeff_zero_right {e : transform_compatible n K} (ψ : Matrix (Fin n') (Fin n) K) (q q' : ℕ) (a : complex_coordinate_condition n K) :
    bracket_transform_coeff L L' e ψ q q' a 0 = 0 := by
  simp [bracket_transform_coeff, pullback_lie_pairing, lie_bracket_pairing, finite_scale_index.L.ad_zero_2]

theorem cubic_mul_vec_of_eigenvector {N : ℕ} (S : transform_compatible N K) (x w : complex_coordinate_condition N K) (a : K) (h1 : S *ᵥ x = a • w) (h2 : S *ᵥ w = a • w) :
    (S * S * S - (5 : K) • (S * S) + (4 : K) • S) *ᵥ x = (a * (a * a) - 5 * (a * a) + 4 * a) • w := by
  have e1 : S *ᵥ (S *ᵥ x) = (a * a) • w := by rw [h1, mulVec_smul, h2, smul_smul]
  have e2 : S *ᵥ (S *ᵥ (S *ᵥ x)) = (a * (a * a)) • w := by rw [e1, mulVec_smul, h2, smul_smul, mul_assoc]
  simp only [add_mulVec, sub_mulVec, smul_matrix_mul_vec, ← mulVec_mulVec]
  rw [e2, e1, h1]
  simp only [smul_smul, add_smul, sub_smul]

theorem eigenvalue_period_bound {N : ℕ} (S : transform_compatible N K) (hP : S * S * S - (5 : K) • (S * S) + (4 : K) • S = 0) :
    ∀ (ρ : AlgebraicClosure K) (v : complex_coordinate_condition N (AlgebraicClosure K)), v ≠ 0 →
      S.map (algebraMap K (AlgebraicClosure K)) *ᵥ v = ρ • v → ∃ t : ℕ, t ≤ 4 ∧ ρ = t := by
  intro ρ v height_cons_one_le_sum wed_100
  set f := algebraMap K (AlgebraicClosure K)
  set S' := S.map f
  have hP' : S' * S' * S' - (5 : AlgebraicClosure K) • (S' * S') + (4 : AlgebraicClosure K) • S' = 0 := by
    ext i j
    have := congrArg (fun M => f (M i j)) hP
    simpa [S', Matrix.mul_apply, map_sum, Finset.sum_mul, Finset.mul_sum, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, map_ofNat] using this
  have := cubic_mul_vec_of_eigenvector S' v v ρ wed_100 wed_100
  rw [hP', zero_mulVec] at this
  have hr := (smul_eq_zero.1 this.symm).resolve_right height_cons_one_le_sum
  have h3 : ρ * ((ρ - 1) * (ρ - 4)) = 0 := by linear_combination hr
  rcases mul_eq_zero.1 h3 with h | h
  · exact ⟨0, by norm_num, by simp [h]⟩
  rcases mul_eq_zero.1 h with h | h
  · exact ⟨1, by norm_num, by simp [sub_eq_zero.1 h]⟩
  · exact ⟨4, le_refl _, by simp [sub_eq_zero.1 h]⟩

end h_arg_14719

section h_arg_11170
variable {n n' : ℕ} {L : IntegralLieBracket n} {L' : IntegralLieBracket n'} {K : Type} [Field K] [CharZero K] {T : Submodule K (complex_coordinate_condition n K)}
  (R : EquivariantProjection L T)

theorem root_bracket_exclusion_criterion {e : transform_compatible n K} (he : e * e = e) (h_loc_22746 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (exists_bounded_automorphy_factor_1 : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.polynomial_family_relation_of_det_bound i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) (j : Fin R.m) : -2 ≤ R.A i j ∧ R.A i j ≤ 2 := by
  by_cases h1 : j = i
  · subst h1; rw [cartan_diagonal_eq_two]; norm_num
  by_cases h2 : j = R.polynomial_family_relation_of_det_bound i
  · subst h2; rw [opposite_root_pairing_eq_neg_two]; norm_num
  have := ad_vanishes_off_paired_roots R he h_loc_22746 hT exists_bounded_automorphy_factor_1 hi j h1 h2
  rw [abs_le] at this
  constructor <;> omega

theorem exists_fixed_root_vector {e : transform_compatible n K} (he : e * e = e) (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (hnab : ∃ a, ad L K (e *ᵥ a) * e ≠ 0) : ∃ i, e *ᵥ R.z i = R.z i := by
  by_contra h
  push_neg at h
  obtain ⟨a, ha⟩ := hnab
  apply ha
  have hy : ∀ y, e *ᵥ y ∈ T := by
    intro y
    have hd : e *ᵥ y = e *ᵥ (y - ∑ j, R.π j *ᵥ y) + ∑ j, e *ᵥ (R.π j *ᵥ y) := by
      rw [← mulVec_sum, ← mulVec_add, sub_add_cancel]
    rw [hd]
    refine Submodule.add_mem _ (mul_vec_mem_of_commute_ad R hT (R.dec y).1) (Submodule.sum_mem _ fun j _ => ?_)
    obtain ⟨c, hc⟩ := projection_eq_smul_generator R j y
    rw [hc, mulVec_smul, (idempotent_weight_vector_dichotomy R he hT j).resolve_left (h j), smul_zero]
    exact Submodule.zero_mem _
  refine matrix_ext_of_mul_vec_eq fun y => ?_
  rw [← mulVec_mulVec, zero_mulVec]
  exact (R.isolate_weight_component _ (hy a)).1 _ (hy y)

theorem root_bracket_vanishing {e : transform_compatible n K} (he : e * e = e) (h_loc_22746 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (exists_bounded_automorphy_factor_1 : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.polynomial_family_relation_of_det_bound i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) :
    let S := ad L K (R.c i) * ad L K (R.c i) * e
    S * S * S - (5 : K) • (S * S) + (4 : K) • S = 0 := by
  intro S
  have hS : ∀ x, S *ᵥ x = ad L K (R.c i) *ᵥ (ad L K (R.c i) *ᵥ (e *ᵥ x)) := fun x => by
    simp only [S, ← mulVec_mulVec]
  have h_loc_16074 : ∀ x, S *ᵥ (e *ᵥ x) = S *ᵥ x := fun x => by
    rw [hS, hS]
    have h2 : e *ᵥ (e *ᵥ x) = e *ᵥ x := by rw [mulVec_mulVec, he]
    rw [h2]
  refine matrix_ext_of_mul_vec_eq fun y => ?_
  rw [zero_mulVec]
  have hy : y = (y - ∑ j, R.π j *ᵥ y) + ∑ j, R.π j *ᵥ y := by abel
  rw [hy, mulVec_add, mulVec_sum]
  have ht : S *ᵥ (y - ∑ j, R.π j *ᵥ y) = (0 : K) • (y - ∑ j, R.π j *ᵥ y) := by
    rw [hS, (R.isolate_weight_component _ (coeff_mem_1 R i)).1 _ (mul_vec_mem_of_commute_ad R hT (R.dec y).1), mulVec_zero, zero_smul]
  rw [cubic_mul_vec_of_eigenvector S _ _ 0 ht ht]
  simp only [mul_zero, sub_zero, add_zero, zero_smul, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨c, hc⟩ := projection_eq_smul_generator R j y
  rw [hc, mulVec_smul]
  have h_loc_20426 : ad L K (R.c i) *ᵥ (ad L K (R.c i) *ᵥ R.z j) = ((R.A i j : K) * R.A i j) • R.z j := by
    rw [((R.isolate_weight_component _ (coeff_mem_1 R i)).2 j).1, mulVec_smul, ((R.isolate_weight_component _ (coeff_mem_1 R i)).2 j).1, smul_smul, root_apply_coroot_1]
  have h1 : S *ᵥ R.z j = ((R.A i j : K) * R.A i j) • (e *ᵥ R.z j) := by
    rw [hS]
    rcases idempotent_weight_vector_dichotomy R he hT j with hj | hj
    · rw [hj, h_loc_20426]
    · rw [hj, mulVec_zero, mulVec_zero, smul_zero]
  have h2 : S *ᵥ (e *ᵥ R.z j) = ((R.A i j : K) * R.A i j) • (e *ᵥ R.z j) := by rw [h_loc_16074, h1]
  rw [cubic_mul_vec_of_eigenvector S _ _ _ h1 h2]
  obtain ⟨evr_100, blm_100⟩ := root_bracket_exclusion_criterion R he h_loc_22746 hT exists_bounded_automorphy_factor_1 hi j
  have hA : (R.A i j * R.A i j) * ((R.A i j * R.A i j) * (R.A i j * R.A i j)) - 5 * ((R.A i j * R.A i j) * (R.A i j * R.A i j)) +
      4 * (R.A i j * R.A i j) = 0 := by
    interval_cases (R.A i j) <;> norm_num
  have hA' : ((R.A i j : K) * R.A i j) * (((R.A i j : K) * R.A i j) * ((R.A i j : K) * R.A i j)) -
      5 * (((R.A i j : K) * R.A i j) * ((R.A i j : K) * R.A i j)) + 4 * ((R.A i j : K) * R.A i j) = 0 := by
    exact_mod_cast congrArg (Int.cast : ℤ → K) hA
  rw [hA', zero_smul, smul_zero]

theorem bounded_trace_multipliers_exist {e : transform_compatible n K} {e' : transform_compatible n' K} {ψ : Matrix (Fin n') (Fin n) K} (hp : ZeroFreePolydisc L L' e e' ψ) (exists_bounded_automorphy_factor_1 : R.EvenHeightInequalities e) :
    ∃ q q' : ℕ, 0 < q ∧ q ≤ 4 * n ∧ 0 < q' ∧ q' ≤ n' ^ 3 ∧ ∀ a b, (q : K) * (ψ *ᵥ a) ⬝ᵥ scaled_mul_mem_filtration L' K *ᵥ ψ *ᵥ b =
      q' * (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace := by
  have hinj := fixed_kernel_trivial hp
  obtain ⟨⟨he, -, h_loc_22746, hnab, h_loc_20622⟩, -, hpe, -, hpa⟩ := hp
  obtain ⟨hT, h_loc_8821, -⟩ := exists_bounded_automorphy_factor_1
  obtain ⟨i, hi⟩ := exists_fixed_root_vector R he hT hnab
  have hng := fixes_successor_vector R he h_loc_22746 hT hi
  have normalized_weight_parameter_eq := fixes_coefficient_of_fixes_vector R he h_loc_22746 hT hi
  have hψ : ∀ a, e *ᵥ a = a → ∀ y, ψ *ᵥ (ad L K a *ᵥ y) = ad L' K (ψ *ᵥ a) *ᵥ (ψ *ᵥ y) := by
    intro a ha y
    have := hpa a
    rw [ha] at this
    rw [mulVec_mulVec, this, ← mulVec_mulVec]
  have nor_101 : ad L K (R.c i) *ᵥ R.z i = (2 : K) • R.z i := by rw [((R.isolate_weight_component _ (coeff_mem_1 R i)).2 i).1, root_apply_coroot_2]
  obtain ⟨q, hq, hqb, hq4⟩ := trace_nat_le_of_eigenvalue_bound (ad L K (R.c i) * ad L K (R.c i) * e) 4
    (eigenvalue_period_bound _ (root_bracket_vanishing R he h_loc_22746 hT h_loc_8821 hi))
  have h_le_3377 : 4 ≤ q := hq4 ⟨R.z i, basis_coordinate_ne_zero R i, by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hi, nor_101, mulVec_smul, nor_101, smul_smul]; norm_num⟩
  have hpc : ψ *ᵥ R.c i = ad L' K (ψ *ᵥ R.z i) *ᵥ (ψ *ᵥ R.z (R.polynomial_family_relation_of_det_bound i)) := hψ _ hi _
  have u1 : ad L' K (ψ *ᵥ R.z i) * ad L' K (ψ *ᵥ R.z (R.polynomial_family_relation_of_det_bound i)) - ad L' K (ψ *ᵥ R.z (R.polynomial_family_relation_of_det_bound i)) * ad L' K (ψ *ᵥ R.z i) =
      ad L' K (ψ *ᵥ R.c i) := by rw [hpc, finite_scale_index.L.ad_mul_vec_eq_commutator]
  have mem_subfield_of_algebraic_sequence : ad L' K (ψ *ᵥ R.c i) * ad L' K (ψ *ᵥ R.z i) - ad L' K (ψ *ᵥ R.z i) * ad L' K (ψ *ᵥ R.c i) =
      (2 : K) • ad L' K (ψ *ᵥ R.z i) := by
    rw [← finite_scale_index.L.ad_mul_vec_eq_commutator, ← hψ _ normalized_weight_parameter_eq, nor_101, mulVec_smul, finite_scale_index.L.ad_smul_of_comm_ring]
  have triple_sub_one_mul_eq_zero : ad L' K (ψ *ᵥ R.c i) * ad L' K (ψ *ᵥ R.z (R.polynomial_family_relation_of_det_bound i)) - ad L' K (ψ *ᵥ R.z (R.polynomial_family_relation_of_det_bound i)) * ad L' K (ψ *ᵥ R.c i) =
      (-2 : K) • ad L' K (ψ *ᵥ R.z (R.polynomial_family_relation_of_det_bound i)) := by
    rw [← finite_scale_index.L.ad_mul_vec_eq_commutator, ← hψ _ normalized_weight_parameter_eq, ((R.isolate_weight_component _ (coeff_mem_1 R i)).2 (R.polynomial_family_relation_of_det_bound i)).1, ((R.isolate_weight_component _ (coeff_mem_1 R i)).2 i).2, root_apply_coroot_2,
      mulVec_smul, finite_scale_index.L.ad_smul_of_comm_ring]
  obtain ⟨q', hq', h_loc_23534, h_arg_49⟩ := weight_bound_of_two_eigenvalue u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero
  have h_le_430 : 4 ≤ q' := h_arg_49 ⟨ψ *ᵥ R.z i, fun h => basis_coordinate_ne_zero R i (hinj _ hi h), by
    rw [← hψ _ normalized_weight_parameter_eq, nor_101, mulVec_smul]⟩
  refine ⟨q, q', by omega, by omega, by omega, h_loc_23534, ?_⟩
  have hcc : bracket_transform_coeff L L' e ψ q q' (R.c i) (R.c i) = 0 := by
    simp only [bracket_transform_coeff, pullback_lie_pairing, lie_bracket_pairing]
    rw [finite_scale_index.L.dot_killing_mul_vec_eq_trace_2, hq', normalized_weight_parameter_eq, hq]; ring
  have fderiv_inv_apply_1 := bracket_transform_add_left (L' := L') he h_loc_22746 hpa q q'
  have h_loc_10533 := bracket_transform_coeff_symmetric (L' := L') ψ he h_loc_22746 q q'
  have homogeneous_directional_derivative_smul : ∀ (c : K) a b, bracket_transform_coeff L L' e ψ q q' (c • a) b = c * bracket_transform_coeff L L' e ψ q q' a b := fun c a b => by
    rw [← bracket_transform_swap, map_smul, bracket_transform_swap, smul_eq_mul]
  have h_loc_13488 : ∀ (c : K) a b, bracket_transform_coeff L L' e ψ q q' a (c • b) = c * bracket_transform_coeff L L' e ψ q q' a b := fun c a b => by
    rw [h_loc_10533, homogeneous_directional_derivative_smul, h_loc_10533]
  have derivation_eq_on_transcendence_basis : ∀ b, bracket_transform_coeff L L' e ψ q q' 0 b = 0 := fun b => by rw [← bracket_transform_swap, map_zero]
  have analytic_norm_bound_eq : ∀ a b, bracket_transform_coeff L L' e ψ q q' a (e *ᵥ b) = bracket_transform_coeff L L' e ψ q q' a b := fun a b => by
    rw [h_loc_10533, bracket_coefficient_projection_invariant he hpe, h_loc_10533]
  have hzs : ∀ s ∈ T, bracket_transform_coeff L L' e ψ q q' (R.z i) s = 0 := by
    intro s hs
    have h := fderiv_inv_apply_1 (R.c i) (R.z i) s
    rw [normalized_weight_parameter_eq, nor_101, (R.isolate_weight_component _ (coeff_mem_1 R i)).1 s hs, bracket_transform_coeff_zero_right, neg_zero, homogeneous_directional_derivative_smul] at h
    exact (mul_eq_zero.1 h).resolve_left two_ne_zero
  have hme_111 : bracket_transform_coeff L L' e ψ q q' (R.z i) (R.z (R.polynomial_family_relation_of_det_bound i)) = 0 := by
    have h := fderiv_inv_apply_1 (R.z i) (R.z (R.polynomial_family_relation_of_det_bound i)) (R.c i)
    have e0 : ad L K (R.z i) *ᵥ R.z (R.polynomial_family_relation_of_det_bound i) = R.c i := rfl
    have e1 : ad L K (R.z i) *ᵥ R.c i = (-2 : K) • R.z i := by
      rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap, nor_101, neg_smul]
    rw [hi, e0, hcc, e1, h_loc_10533, homogeneous_directional_derivative_smul] at h
    have h2 : (2 : K) * bracket_transform_coeff L L' e ψ q q' (R.z i) (R.z (R.polynomial_family_relation_of_det_bound i)) = 0 := by linear_combination -h
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  have h_loc_114 : ∀ j, e *ᵥ R.z j = R.z j → j ≠ R.polynomial_family_relation_of_det_bound i → bracket_transform_coeff L L' e ψ q q' (R.z i) (R.z j) = 0 := by
    intro j hj hj2
    have : ∃ s ∈ T, R.α i s + R.α j s ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hj2 (R.inj j (R.polynomial_family_relation_of_det_bound i) fun s hs => by rw [((R.isolate_weight_component s hs).2 i).2]; linear_combination hc s hs)
    obtain ⟨s, hs, eva_108⟩ := this
    have hs' := mul_vec_mem_of_commute_ad R hT hs
    have h := fderiv_inv_apply_1 s (R.z i) (R.z j)
    rw [((R.isolate_weight_component _ hs').2 i).1, ((R.isolate_weight_component _ hs').2 j).1, root_fixed_by_projection R h_loc_22746 hT hi hs, root_fixed_by_projection R h_loc_22746 hT hj hs, homogeneous_directional_derivative_smul, h_loc_13488] at h
    have h2 : (R.α i s + R.α j s) * bracket_transform_coeff L L' e ψ q q' (R.z i) (R.z j) = 0 := by linear_combination h
    exact (mul_eq_zero.1 h2).resolve_left eva_108
  have h_loc_24622 : ∀ b, bracket_transform_coeff L L' e ψ q q' (R.z i) b = 0 := by
    intro b
    rw [← analytic_norm_bound_eq, h_loc_10533]
    have hd : e *ᵥ b = e *ᵥ (b - ∑ j, R.π j *ᵥ b) + ∑ j, e *ᵥ (R.π j *ᵥ b) := by
      rw [← mulVec_sum, ← mulVec_add, sub_add_cancel]
    rw [hd, ← bracket_transform_swap, map_add, map_sum, bracket_transform_swap, h_loc_10533, hzs _ (mul_vec_mem_of_commute_ad R hT (R.dec b).1), zero_add]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [bracket_transform_swap]
    obtain ⟨c, hc⟩ := projection_eq_smul_generator R j b
    rw [hc, mulVec_smul, homogeneous_directional_derivative_smul]
    rcases idempotent_weight_vector_dichotomy R he hT j with hj | hj
    · rw [hj, h_loc_10533]
      by_cases hj2 : j = R.polynomial_family_relation_of_det_bound i
      · subst hj2; rw [hme_111, mul_zero]
      · rw [h_loc_114 j hj hj2, mul_zero]
    · rw [hj, derivation_eq_on_transcendence_basis, mul_zero]
  let V : Submodule K (complex_coordinate_condition n K) := LinearMap.range e.mulVecLin ⊓ ⨅ b, LinearMap.ker (killing_linear_form L L' e ψ q q' b)
  have h_loc_24481 : ∀ y, y ∈ V ↔ e *ᵥ y = y ∧ ∀ b, bracket_transform_coeff L L' e ψ q q' y b = 0 := by
    intro y
    simp only [V, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.mem_range,
      Matrix.mulVecLin_apply, bracket_transform_swap]
    constructor
    · rintro ⟨⟨y', hy'⟩, h⟩
      exact ⟨by rw [← hy', mulVec_mulVec, he], h⟩
    · rintro ⟨h1, h⟩
      exact ⟨⟨y, h1⟩, h⟩
  have h_loc_13353 : V ≤ LinearMap.range e.mulVecLin := inf_le_left
  have h_mem_1742 : ∀ a, ∀ y ∈ V, ad L K (e *ᵥ a) *ᵥ y ∈ V := by
    intro a y hy
    obtain ⟨h_loc_17223, hD⟩ := (h_loc_24481 y).1 hy
    have h_loc_7203 : e *ᵥ (e *ᵥ a) = e *ᵥ a := by rw [mulVec_mulVec, he]
    refine (h_loc_24481 _).2 ⟨by rw [← commute_mul_vec (h_loc_22746 _ h_loc_7203) y, h_loc_17223], fun b => ?_⟩
    rw [fderiv_inv_apply_1, hD, neg_zero]
  have h_mem_2186 : R.z i ∈ V := (h_loc_24481 _).2 ⟨hi, h_loc_24622⟩
  rcases h_loc_20622 V h_loc_13353 h_mem_1742 with h0 | h1
  · exfalso
    rw [h0] at h_mem_2186
    exact basis_coordinate_ne_zero R i ((Submodule.mem_bot K).1 h_mem_2186)
  · intro a b
    have : e *ᵥ a ∈ V := by rw [h1]; exact ⟨a, rfl⟩
    have h2 := ((h_loc_24481 _).1 this).2 b
    rw [bracket_coefficient_projection_invariant he hpe] at h2
    exact sub_eq_zero.1 h2

theorem projection_injectivity_and_trace_identity : differential_regularity := by
  intro n n' L L' K _ _ T R e e' ψ _ _ hp exists_bounded_automorphy_factor_1
  have hp' := hp
  have hsl' := exists_bounded_automorphy_factor_1
  obtain ⟨hT, h_loc_8821, -⟩ := hsl'
  obtain ⟨⟨he, -, h_loc_22746, -, -⟩, -, -, -, -⟩ := hp'
  exact ⟨fixed_kernel_trivial hp, bounded_trace_multipliers_exist R hp exists_bounded_automorphy_factor_1, fun s hs => mul_vec_mem_of_commute_ad R hT hs, fun i => ⟨idempotent_weight_vector_dichotomy R he hT i,
    root_bracket_vanishing_criterion R he h_loc_22746 hT h_loc_8821 i, fun hi => ⟨fixes_successor_vector R he h_loc_22746 hT hi, root_bracket_support_criterion R he h_loc_22746 hT h_loc_8821 hi,
      fun j h1 h2 => ad_vanishes_off_paired_roots R he h_loc_22746 hT h_loc_8821 hi j h1 h2⟩⟩⟩

end h_arg_11170

end finite_scale_index.finitary_prime_condition
