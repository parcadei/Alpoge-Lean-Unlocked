module

public import P.MatrixOrbitCondition_M22951

@[expose] public section

namespace Corollaries_1.GaloisPrime

open Matrix MulAction

open scoped MatrixGroups Classical

section h_arg_13470

variable {F : Type*} [Field F]

noncomputable def binary_matrix_transform (A : Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin 2) (Fin 2) F :=
  A - (A.trace / 2) • 1

def is_nonscalar_matrix (A : Matrix (Fin 2) (Fin 2) F) : Prop :=
  A 0 1 ≠ 0 ∨ A 1 0 ≠ 0 ∨ A 0 0 ≠ A 1 1

lemma traceless_part_entries (h2 : (2 : F) ≠ 0) (A : Matrix (Fin 2) (Fin 2) F) :
    binary_matrix_transform A = !![(A 0 0 - A 1 1) / 2, A 0 1; A 1 0, (A 1 1 - A 0 0) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [binary_matrix_transform, trace_fin_two] <;> field_simp <;> ring

lemma trace_traceless_part (h2 : (2 : F) ≠ 0) (A : Matrix (Fin 2) (Fin 2) F) :
    (binary_matrix_transform A).trace = 0 := by
  rw [traceless_part_entries h2, trace_fin_two_of]
  ring

lemma matrix_eq_scalar_add_traceless (A : Matrix (Fin 2) (Fin 2) F) :
    A = (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) F) + binary_matrix_transform A := by
  simp [binary_matrix_transform]

lemma commute_traceless_part (A : Matrix (Fin 2) (Fin 2) F) :
    A * binary_matrix_transform A = binary_matrix_transform A * A := by
  simp [binary_matrix_transform, mul_sub, sub_mul]

lemma sq_eq_neg_det_smul_of_trace_zero {J : Matrix (Fin 2) (Fin 2) F} (blo_104 : J.trace = 0) :
    J * J = (-J.det) • (1 : Matrix (Fin 2) (Fin 2) F) := by
  rw [trace_fin_two] at blo_104
  have h_loc_5274 : J 1 1 = -J 0 0 := by linear_combination blo_104
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, det_fin_two, h_loc_5274] <;> ring

lemma eq_smul_traceless_part (h2 : (2 : F) ≠ 0) {A J : Matrix (Fin 2) (Fin 2) F}
    (hA : is_nonscalar_matrix A) (blo_104 : J.trace = 0) (hc : A * J = J * A) :
    ∃ c : F, J = c • binary_matrix_transform A := by
  rw [trace_fin_two] at blo_104
  have h_loc_5274 : J 1 1 = -J 0 0 := by linear_combination blo_104
  have symplectic_entry_eq_dot_product := congrFun (congrFun hc 0) 0
  have h_loc_17818 := congrFun (congrFun hc 0) 1
  have frame_sub_ne_zero := congrFun (congrFun hc 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h_loc_5274] at symplectic_entry_eq_dot_product h_loc_17818 frame_sub_ne_zero
  rw [traceless_part_entries h2]
  rcases hA with hb | hc' | hd
  · refine ⟨J 0 1 / A 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h_loc_5274] <;> field_simp <;>
      (first
        | linear_combination h_loc_17818
        | linear_combination -h_loc_17818
        | linear_combination symplectic_entry_eq_dot_product)
  · refine ⟨J 1 0 / A 1 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h_loc_5274] <;> field_simp <;>
      (first
        | linear_combination frame_sub_ne_zero
        | linear_combination -frame_sub_ne_zero
        | linear_combination symplectic_entry_eq_dot_product
        | linear_combination -symplectic_entry_eq_dot_product)
  · have hd' : A 0 0 - A 1 1 ≠ 0 := sub_ne_zero.mpr hd
    refine ⟨2 * J 0 0 / (A 0 0 - A 1 1), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h_loc_5274] <;> field_simp <;>
      (first
        | linear_combination frame_sub_ne_zero
        | linear_combination -frame_sub_ne_zero
        | linear_combination h_loc_17818
        | linear_combination -h_loc_17818
        | ring)

end h_arg_13470


section Modular

variable {p : ℕ} [Fact p.Prime]

lemma two_ne_zero_mod_prime (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  have := (Fact.out : p.Prime).two_le
  omega

lemma exists_scalar_of_mem_center {g : GL (Fin 2) (ZMod p)}
    (hg : g ∈ Subgroup.center (GL (Fin 2) (ZMod p))) : ∃ a : ZMod p, g.1 = a • 1 := by
  obtain ⟨a, ha⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hg
  exact ⟨a, by rw [← ha]; simp [Matrix.smul_one_eq_diagonal]⟩

lemma scalar_mem_center {g : GL (Fin 2) (ZMod p)} (a : ZMod p)
    (h : g.1 = a • 1) : g ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
  rw [Subgroup.mem_center_iff]
  intro x
  ext1
  simp [h]

lemma nonscalar_of_not_mem_center {g : GL (Fin 2) (ZMod p)}
    (hg : g ∉ Subgroup.center (GL (Fin 2) (ZMod p))) : is_nonscalar_matrix g.1 := by
  by_contra h
  simp only [is_nonscalar_matrix, not_or, not_not] at h
  obtain ⟨hei_103, hlo_156, hd⟩ := h
  apply hg
  refine scalar_mem_center (g.1 0 0) ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hei_103, hlo_156, hd]

lemma scalar_add_nilpotent_pow {s : ZMod p} {T : Matrix (Fin 2) (Fin 2) (ZMod p)} (hT : T * T = 0)
    (k : ℕ) : (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + T) ^ (k + 1) =
      s ^ (k + 1) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) +
        (((k + 1 : ℕ) : ZMod p) * s ^ k) • T := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
      hT, smul_zero, add_zero]
    push_cast
    module

lemma det_traceless_part_ne_zero_of_noncentral (hp : p ≠ 2) {G : Subgroup (GL (Fin 2) (ZMod p))}
    (hG : ¬ p ∣ Nat.card G) {g : GL (Fin 2) (ZMod p)} (h_le_7478 : g ∈ G)
    (hg : g ∉ Subgroup.center (GL (Fin 2) (ZMod p))) : (binary_matrix_transform g.1).det ≠ 0 := by
  have h2 := two_ne_zero_mod_prime hp
  intro dif_105
  set T := binary_matrix_transform g.1 with h_arg_14208
  set s := g.1.trace / 2 with hs
  have hT : T * T = 0 := by
    rw [sq_eq_neg_det_smul_of_trace_zero (trace_traceless_part h2 _), dif_105]
    simp
  have adj_101 : T ≠ 0 := by
    intro h0
    apply hg
    refine scalar_mem_center s ?_
    rw [matrix_eq_scalar_add_traceless g.1, ← h_arg_14208, h0, add_zero]
  have hm := orderOf_pos g
  obtain ⟨k, hk⟩ : ∃ k, orderOf g = k + 1 := ⟨orderOf g - 1, by omega⟩
  have ten_101 := scalar_add_nilpotent_pow (s := s) hT k
  rw [← matrix_eq_scalar_add_traceless, ← hk] at ten_101
  have h1 : g.1 ^ orderOf g = 1 := by rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]; rfl
  rw [h1] at ten_101
  have trace_bound_of_entry_bounds := congrArg Matrix.trace ten_101
  rw [trace_add, trace_smul, trace_smul, trace_traceless_part h2, trace_one] at trace_bound_of_entry_bounds
  simp only [Fintype.card_fin, smul_eq_mul, mul_zero, add_zero] at trace_bound_of_entry_bounds
  have hs1 : s ^ orderOf g = 1 := by
    have h2' : ((2 : ℕ) : ZMod p) ≠ 0 := by exact_mod_cast h2
    exact mul_right_cancel₀ h2' (trace_bound_of_entry_bounds.symm.trans (one_mul _).symm)
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hs1
    exact zero_ne_one hs1
  rw [hs1, one_smul] at ten_101
  have hz : ((orderOf g : ZMod p) * s ^ k) • T = 0 := by
    rw [← add_right_inj (1 : Matrix (Fin 2) (Fin 2) (ZMod p)), add_zero]
    exact ten_101.symm
  rw [smul_eq_zero, mul_eq_zero] at hz
  rcases hz with (ten_101 | ten_101) | ten_101
  · rw [CharP.cast_eq_zero_iff (ZMod p) p] at ten_101
    apply hG
    have hdvd := orderOf_dvd_natCard (⟨g, h_le_7478⟩ : G)
    rw [Subgroup.orderOf_mk] at hdvd
    exact ten_101.trans hdvd
  · exact pow_ne_zero k hs0 ten_101
  · exact adj_101 ten_101

noncomputable scoped instance h_arg_10240 : Fintype (GaloisField p 2) := Fintype.ofFinite _

lemma exists_square_root_quadratic (hp : p ≠ 2) (a : ZMod p) (ha : a ≠ 0) :
    ∃ c : GaloisField p 2, c * c = algebraMap (ZMod p) (GaloisField p 2) a := by
  have hchar : ringChar (GaloisField p 2) ≠ 2 := by
    rw [ringChar.eq (GaloisField p 2) p]
    exact hp
  have eva_108 : algebraMap (ZMod p) (GaloisField p 2) a ≠ 0 :=
    (map_ne_zero (algebraMap (ZMod p) (GaloisField p 2))).mpr ha
  have hcard : Fintype.card (GaloisField p 2) = p ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p 2 (by norm_num)]
  obtain ⟨r, hr⟩ := ((Fact.out : p.Prime).odd_of_ne_two hp)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : p ^ 2 / 2 = (p - 1) * (r + 1) := by
    rw [hr, Nat.add_sub_cancel]
    have : (2 * r + 1) ^ 2 = 2 * (2 * r * (r + 1)) + 1 := by ring
    rw [this, Nat.mul_add_div (by norm_num)]
    norm_num
  have hsq : algebraMap (ZMod p) (GaloisField p 2) a ^ (Fintype.card (GaloisField p 2) / 2) =
      1 := by
    rw [hcard, parabolic_lie_automorphism_exp_of_nilpotent_ad, pow_mul, ← map_pow, ZMod.pow_card_sub_one_eq_one ha, map_one, one_pow]
  obtain ⟨c, hc⟩ := (FiniteField.isSquare_iff hchar eva_108).mpr hsq
  exact ⟨c, hc.symm⟩

end Modular

section derivation_place_condition

variable {p : ℕ} [Fact p.Prime]

noncomputable def gl_base_change_quadratic (p : ℕ) [Fact p.Prime] :
    GL (Fin 2) (ZMod p) →* GL (Fin 2) (GaloisField p 2) :=
  GeneralLinearGroup.map (algebraMap (ZMod p) (GaloisField p 2))

lemma coe_gl_quadratic_base_change (g : GL (Fin 2) (ZMod p)) :
    (gl_base_change_quadratic p g).1 = g.1.map (algebraMap (ZMod p) (GaloisField p 2)) := rfl

def matrix_subgroup_condition_1 (G : Subgroup (GL (Fin 2) (ZMod p)))
    (J : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) : Prop :=
  J * J = 1 ∧ J.trace = 0 ∧ ∃ h ∈ G, h ∉ Subgroup.center (GL (Fin 2) (ZMod p)) ∧
    (gl_base_change_quadratic p h).1 * J = J * (gl_base_change_quadratic p h).1

abbrev idempotent_transform_condition (G : Subgroup (GL (Fin 2) (ZMod p))) : Type :=
  {J : Matrix (Fin 2) (Fin 2) (GaloisField p 2) // matrix_subgroup_condition_1 G J}

lemma matrix_condition_conjugate {G : Subgroup (GL (Fin 2) (ZMod p))}
    {J : Matrix (Fin 2) (Fin 2) (GaloisField p 2)} (blo_104 : matrix_subgroup_condition_1 G J) (g : G) :
    matrix_subgroup_condition_1 G ((gl_base_change_quadratic p g).1 * J * (gl_base_change_quadratic p g)⁻¹.1) := by
  obtain ⟨h1, h2, h, hG, int_109, hc⟩ := blo_104
  set A := gl_base_change_quadratic p g
  have hAB : A.1 * A⁻¹.1 = 1 := A.mul_inv
  have hBA : A⁻¹.1 * A.1 = 1 := A.inv_mul
  refine ⟨?_, ?_, g * h * (g : GL (Fin 2) (ZMod p))⁻¹,
    G.mul_mem (G.mul_mem g.2 hG) (G.inv_mem g.2), ?_, ?_⟩
  · calc A.1 * J * A⁻¹.1 * (A.1 * J * A⁻¹.1) = A.1 * (J * (A⁻¹.1 * A.1) * J) * A⁻¹.1 := by
          simp only [mul_assoc]
      _ = 1 := by rw [hBA, mul_one, h1, mul_one, hAB]
  · rw [Matrix.trace_mul_cycle, hBA, Matrix.one_mul, h2]
  · intro hz
    apply int_109
    have := (inferInstance : (Subgroup.center (GL (Fin 2) (ZMod p))).Normal).conj_mem _ hz
      (g : GL (Fin 2) (ZMod p))⁻¹
    simpa [mul_assoc] using this
  · have hH : (gl_base_change_quadratic p (g * h * (g : GL (Fin 2) (ZMod p))⁻¹)).1 =
        A.1 * (gl_base_change_quadratic p h).1 * A⁻¹.1 := by
      simp [A, map_mul, map_inv]
    rw [hH]
    set H := (gl_base_change_quadratic p h).1
    calc A.1 * H * A⁻¹.1 * (A.1 * J * A⁻¹.1) = A.1 * H * (A⁻¹.1 * A.1) * J * A⁻¹.1 := by
          simp only [mul_assoc]
      _ = A.1 * (H * J) * A⁻¹.1 := by rw [hBA, mul_one]; simp only [mul_assoc]
      _ = A.1 * (J * H) * A⁻¹.1 := by rw [hc]
      _ = A.1 * J * (A⁻¹.1 * A.1) * H * A⁻¹.1 := by rw [hBA, mul_one]; simp only [mul_assoc]
      _ = A.1 * J * A⁻¹.1 * (A.1 * H * A⁻¹.1) := by simp only [mul_assoc]

noncomputable scoped instance (G : Subgroup (GL (Fin 2) (ZMod p))) : MulAction G (idempotent_transform_condition G) where
  smul g J := ⟨(gl_base_change_quadratic p g).1 * J.1 * (gl_base_change_quadratic p g)⁻¹.1, matrix_condition_conjugate J.2 g⟩
  one_smul J := Subtype.ext (by
    change (gl_base_change_quadratic p ((1 : G) : GL (Fin 2) (ZMod p))).1 * J.1 *
      (gl_base_change_quadratic p ((1 : G) : GL (Fin 2) (ZMod p)))⁻¹.1 = J.1
    simp)
  mul_smul g h J := Subtype.ext (by
    change (gl_base_change_quadratic p ((g * h : G) : GL (Fin 2) (ZMod p))).1 * J.1 *
      (gl_base_change_quadratic p ((g * h : G) : GL (Fin 2) (ZMod p)))⁻¹.1 =
      (gl_base_change_quadratic p g).1 * ((gl_base_change_quadratic p h).1 * J.1 * (gl_base_change_quadratic p h)⁻¹.1) * (gl_base_change_quadratic p g)⁻¹.1
    simp [map_mul, mul_assoc])

lemma smul_eq_conjugation {G : Subgroup (GL (Fin 2) (ZMod p))} (g : G) (J : idempotent_transform_condition G) :
    (g • J).1 = (gl_base_change_quadratic p g).1 * J.1 * (gl_base_change_quadratic p g)⁻¹.1 := rfl

lemma quadratic_base_change_commutes {G : Subgroup (GL (Fin 2) (ZMod p))} (g : G) (J : idempotent_transform_condition G) :
    g • J = J ↔ (gl_base_change_quadratic p g).1 * J.1 = J.1 * (gl_base_change_quadratic p g).1 := by
  have hAB : (gl_base_change_quadratic p g).1 * (gl_base_change_quadratic p g)⁻¹.1 = 1 := (gl_base_change_quadratic p g).mul_inv
  have hBA : (gl_base_change_quadratic p g)⁻¹.1 * (gl_base_change_quadratic p g).1 = 1 := (gl_base_change_quadratic p g).inv_mul
  rw [Subtype.ext_iff, smul_eq_conjugation]
  constructor
  · intro h
    calc (gl_base_change_quadratic p g).1 * J.1 = (gl_base_change_quadratic p g).1 * J.1 * (gl_base_change_quadratic p g)⁻¹.1 * (gl_base_change_quadratic p g).1 := by
          rw [mul_assoc _ (gl_base_change_quadratic p g)⁻¹.1, hBA, mul_one]
      _ = J.1 * (gl_base_change_quadratic p g).1 := by rw [h]
  · intro h
    rw [h, mul_assoc, hAB, mul_one]

lemma matrix_condition_neg {G : Subgroup (GL (Fin 2) (ZMod p))}
    {J : Matrix (Fin 2) (Fin 2) (GaloisField p 2)} (blo_104 : matrix_subgroup_condition_1 G J) : matrix_subgroup_condition_1 G (-J) := by
  obtain ⟨h1, h2, h, hG, int_109, hc⟩ := blo_104
  exact ⟨by rw [neg_mul_neg, h1], by rw [trace_neg, h2, neg_zero], h, hG, int_109,
    by rw [Matrix.mul_neg, Matrix.neg_mul, hc]⟩

end derivation_place_condition

section Fixed

variable {p : ℕ} [Fact p.Prime] {G : Subgroup (GL (Fin 2) (ZMod p))}

lemma two_ne_zero_galois_field (hp : p ≠ 2) : (2 : GaloisField p 2) ≠ 0 := by
  have := (map_ne_zero (algebraMap (ZMod p) (GaloisField p 2))).mpr (two_ne_zero_mod_prime hp)
  rwa [map_ofNat] at this

lemma map_traceless_part_quadratic (hp : p ≠ 2) (g : GL (Fin 2) (ZMod p)) :
    (binary_matrix_transform g.1).map (algebraMap (ZMod p) (GaloisField p 2)) =
      binary_matrix_transform (gl_base_change_quadratic p g).1 := by
  rw [traceless_part_entries (two_ne_zero_mod_prime hp), traceless_part_entries (two_ne_zero_galois_field hp),
    coe_gl_quadratic_base_change]
  ext i j
  have h_loc_17924 : algebraMap (ZMod p) (GaloisField p 2) 2 = 2 := map_ofNat _ 2
  fin_cases i <;> fin_cases j <;> simp [map_div₀, h_loc_17924]

lemma nonscalar_base_change {g : GL (Fin 2) (ZMod p)} (hg : is_nonscalar_matrix g.1) :
    is_nonscalar_matrix (gl_base_change_quadratic p g).1 := by
  have hinj := (algebraMap (ZMod p) (GaloisField p 2)).injective
  simp only [is_nonscalar_matrix, coe_gl_quadratic_base_change, Matrix.map_apply] at hg ⊢
  rcases hg with h | h | h
  · exact Or.inl ((map_ne_zero _).mpr h)
  · exact Or.inr (Or.inl ((map_ne_zero _).mpr h))
  · exact Or.inr (Or.inr fun e => h (hinj e))

lemma noncentral_element_fixed_space (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) (h : G)
    (hh : (h : GL (Fin 2) (ZMod p)) ∉ Subgroup.center (GL (Fin 2) (ZMod p))) :
    ∃ c : GaloisField p 2, c ≠ 0 ∧ matrix_subgroup_condition_1 G (c • binary_matrix_transform (gl_base_change_quadratic p h).1) ∧
      ∀ J : idempotent_transform_condition G, h • J = J ↔ (J.1 = c • binary_matrix_transform (gl_base_change_quadratic p h).1 ∨
        J.1 = -(c • binary_matrix_transform (gl_base_change_quadratic p h).1)) := by
  set φ := algebraMap (ZMod p) (GaloisField p 2) with hφ
  set D := (binary_matrix_transform (h : GL (Fin 2) (ZMod p)).1).det with hD
  have hD0 : D ≠ 0 := det_traceless_part_ne_zero_of_noncentral hp hG h.2 hh
  obtain ⟨c, hc⟩ := exists_square_root_quadratic hp (-D⁻¹) (neg_ne_zero.mpr (inv_ne_zero hD0))
  set T := binary_matrix_transform (gl_base_change_quadratic p h).1 with hT
  have h2 := two_ne_zero_galois_field hp
  have h_loc_3664 : T.trace = 0 := trace_traceless_part h2 _
  have h_ne_zero_108 : T.det = φ D := by
    rw [hT, ← map_traceless_part_quadratic hp, hD, RingHom.map_det]
    rfl
  have h_loc_10516 : T * T = (-φ D) • (1 : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) := by
    rw [sq_eq_neg_det_smul_of_trace_zero h_loc_3664, h_ne_zero_108]
  have h_ne_zero_238 : φ D ≠ 0 := (map_ne_zero φ).mpr hD0
  have h_ne_zero_817 : c * c * -φ D = 1 := by
    rw [hc, map_neg, map_inv₀, neg_mul_neg, inv_mul_cancel₀ h_ne_zero_238]
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at h_ne_zero_817
  have hsq : ∀ c' : GaloisField p 2, (c' • T) * (c' • T) =
      (c' * c' * -φ D) • (1 : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) := by
    intro c'
    rw [smul_mul_smul_comm, h_loc_10516, smul_smul]
  have hcomm : (gl_base_change_quadratic p h).1 * T = T * (gl_base_change_quadratic p h).1 := commute_traceless_part _
  have h_loc_23654 : matrix_subgroup_condition_1 G (c • T) :=
    ⟨by rw [hsq, h_ne_zero_817, one_smul], by rw [trace_smul, h_loc_3664, smul_zero], h, h.2, hh,
      by rw [Matrix.mul_smul, hcomm, Matrix.smul_mul]⟩
  refine ⟨c, hc0, h_loc_23654, fun J => ?_⟩
  rw [quadratic_base_change_commutes]
  constructor
  · intro blo_104
    obtain ⟨c', hc'⟩ := eq_smul_traceless_part h2
      (nonscalar_base_change (nonscalar_of_not_mem_center hh)) J.2.2.1 blo_104
    have h_le_2654 := J.2.1
    rw [hc', hsq] at h_le_2654
    have e1 : c' * c' * -φ D = 1 := by
      have := congrFun (congrFun h_le_2654 0) 0
      simpa using this
    have hcc : c' * c' = c * c :=
      mul_right_cancel₀ (neg_ne_zero.mpr h_ne_zero_238) (e1.trans h_ne_zero_817.symm)
    rcases mul_self_eq_mul_self_iff.mp hcc with e | e
    · left
      rw [hc', e]
    · right
      rw [hc', e, neg_smul]
  · rintro (blo_104 | blo_104) <;> rw [blo_104]
    · rw [Matrix.mul_smul, hcomm, Matrix.smul_mul]
    · rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, hcomm, Matrix.smul_mul]

lemma card_fixed_idempotents_eq_two (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) (h : G)
    (hh : (h : GL (Fin 2) (ZMod p)) ∉ Subgroup.center (GL (Fin 2) (ZMod p))) :
    Fintype.card (fixedBy (idempotent_transform_condition G) h) = 2 := by
  obtain ⟨c, hc0, h_loc_23654, hfix⟩ := noncentral_element_fixed_space hp hG h hh
  set P : idempotent_transform_condition G := ⟨_, h_loc_23654⟩ with hP
  set Q : idempotent_transform_condition G := ⟨_, matrix_condition_neg h_loc_23654⟩ with hQ
  have hPQ : P ≠ Q := by
    intro e
    have e' : c • binary_matrix_transform (gl_base_change_quadratic p h).1 = -(c • binary_matrix_transform (gl_base_change_quadratic p h).1) :=
      congrArg Subtype.val e
    have h0 : c • binary_matrix_transform (gl_base_change_quadratic p h).1 = 0 := by
      have h2 : (2 : GaloisField p 2) • (c • binary_matrix_transform (gl_base_change_quadratic p h).1) = 0 := by
        rw [two_smul]
        nth_rewrite 1 [e']
        exact neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left (two_ne_zero_galois_field hp)
    have h1 := h_loc_23654.1
    rw [h0, Matrix.zero_mul] at h1
    exact zero_ne_one h1
  have h_loc_4613 : fixedBy (idempotent_transform_condition G) h = {P, Q} := by
    ext J
    rw [mem_fixedBy, hfix, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff,
      Subtype.ext_iff]
  rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, h_loc_4613, Set.ncard_pair hPQ]

lemma central_smul_idempotent_eq_self (g : G)
    (hg : (g : GL (Fin 2) (ZMod p)) ∈ Subgroup.center (GL (Fin 2) (ZMod p))) (J : idempotent_transform_condition G) :
    g • J = J := by
  rw [quadratic_base_change_commutes]
  obtain ⟨a, ha⟩ := exists_scalar_of_mem_center hg
  have is_unit_of_matrix_base_change : (g : GL (Fin 2) (ZMod p)).1.map (algebraMap (ZMod p) (GaloisField p 2)) =
      algebraMap (ZMod p) (GaloisField p 2) a • (1 : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) := by
    rw [ha]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [coe_gl_quadratic_base_change, is_unit_of_matrix_base_change, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

end Fixed

end Corollaries_1.GaloisPrime
