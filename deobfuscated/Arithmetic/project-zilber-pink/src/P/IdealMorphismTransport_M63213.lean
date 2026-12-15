module
public import P.TriangularWeightAdd_M97135
public import P.ConstantHasDegreeZero_M75388

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.RankOneRootRelations

open Matrix Complex

variable {g M : ℕ}

def polynomial_matrix_bounds (M d H E : ℕ) (F : polynomial_index_space_1 g) : Prop :=
  defined_over_with_bound ⊤ M F ∧ period_degree_condition d F ∧ ∀ m : upper_triangular_indices g → ℤ, ∃ w : Fin (8 * M ^ 2) → ℤ,
    fourier_coefficient_linear_map M d m F = ∑ j, (w j : ℂ) * residue_character_component M ^ (j : ℕ) ∧
      ∑ j, |w j| ≤ H * ((triangular_index_weight_1 m).toNat + 1) ^ E

private theorem residue_character_order_dvd (hM : 0 < M) : residue_character_component M ^ (8 * M ^ 2) = 1 := by
  rw [residue_character_component, ← Complex.exp_nat_mul]
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I := by
    push_cast
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

private theorem exists_residue_sum_with_bounded_coefficients (hM : 0 < M) {ι : Type*} (s : Finset ι) (c : ι → ℤ) (n : ι → ℕ) :
    ∃ w : Fin (8 * M ^ 2) → ℤ, ∑ i ∈ s, (c i : ℂ) * residue_character_component M ^ n i = ∑ j, (w j : ℂ) * residue_character_component M ^ (j : ℕ) ∧
      ∑ j, |w j| ≤ ∑ i ∈ s, |c i| := by
  classical
  have hN : 0 < 8 * M ^ 2 := by positivity
  let f : ι → Fin (8 * M ^ 2) := fun i => ⟨n i % (8 * M ^ 2), Nat.mod_lt _ hN⟩
  have ten_101 : ∀ i, residue_character_component M ^ n i = residue_character_component M ^ (f i : ℕ) := fun i => by
    conv_lhs => rw [← Nat.div_add_mod (n i) (8 * M ^ 2)]
    rw [pow_add, pow_mul, residue_character_order_dvd hM, one_pow, one_mul]
  refine ⟨fun j => ∑ i ∈ s with f i = j, c i, ?_, ?_⟩
  · calc ∑ i ∈ s, (c i : ℂ) * residue_character_component M ^ n i = ∑ i ∈ s, (c i : ℂ) * residue_character_component M ^ (f i : ℕ) :=
          Finset.sum_congr rfl fun i _ => by rw [ten_101]
      _ = ∑ j, ∑ i ∈ s with f i = j, (c i : ℂ) * residue_character_component M ^ (f i : ℕ) := (Finset.sum_fiberwise s f _).symm
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          push_cast
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [(Finset.mem_filter.mp hi).2]
  · calc ∑ j, |∑ i ∈ s with f i = j, c i| ≤ ∑ j, ∑ i ∈ s with f i = j, |c i| :=
          Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ s, |c i| := Finset.sum_fiberwise s f _

private theorem triangular_weight_sub (m m₁ : upper_triangular_indices g → ℤ) :
    triangular_index_weight_1 (m - m₁) = triangular_index_weight_1 m - triangular_index_weight_1 m₁ := by
  simp only [triangular_index_weight_1, Pi.sub_apply, Finset.sum_sub_distrib]

private theorem fourier_coeff_one (hM : 0 < M) (d₀ : ℕ) {F : polynomial_index_space_1 g}
    (hF : ∀ x : complex_coordinate_domain g, F.1 x = x.1 none ^ d₀) (m : upper_triangular_indices g → ℤ) :
    fourier_coefficient_linear_map M d₀ m F = if m = 0 then 1 else 0 := by
  have hadm : triangular_exponent_condition (0 : upper_triangular_indices g → ℤ) := fun p => by simp
  rw [period_series_of_locally_finite_weights hM (I := Unit) (d := fun _ => d₀) (m := fun _ => 0) (a := fun _ => 1)
    (fun _ => hadm) (fun _ _ => Set.toFinite _) (fun x => ⟨?_, (hasSum_fintype _).summable⟩) d₀ m]
  · simp [eq_comm]
  · rw [hF x]
    convert hasSum_fintype (fun _ : Unit => (1 : ℂ) * theta_exponential_summand M d₀ (0 : upper_triangular_indices g → ℤ) x.1) using 1
    simp [theta_exponential_summand]

theorem abs_entry_le_triangular_weight_bound {m : upper_triangular_indices g → ℤ} (hm : triangular_exponent_condition m) {T : ℤ}
    (hT : triangular_index_weight_1 m ≤ T) (p : upper_triangular_indices g) : |m p| ≤ T := by
  have hdiag : ∀ j, 0 ≤ m (diagonal_index j) := fun j => by
    have h1 : 2 * |m (diagonal_index j)| ≤ m (diagonal_index j) + m (diagonal_index j) := hm (diagonal_index j)
    have h2 := abs_nonneg (m (diagonal_index j))
    linarith
  have hle : ∀ j, m (diagonal_index j) ≤ T := fun j =>
    (Finset.single_le_sum (fun i _ => hdiag i) (Finset.mem_univ j)).trans hT
  have h1 := hm p
  have h2 := hle p.1.1
  have h3 := hle p.1.2
  linarith

theorem polynomial_matrix_bounds.mono {d H H' E E' : ℕ} {F : polynomial_index_space_1 g} (hF : polynomial_matrix_bounds M d H E F) (hH : H ≤ H') (hE : E ≤ E') :
    polynomial_matrix_bounds M d H' E' F := by
  refine ⟨hF.1, hF.2.1, fun m => ?_⟩
  obtain ⟨w, hw, hb⟩ := hF.2.2 m
  refine ⟨w, hw, hb.trans ?_⟩
  have h1 : (1 : ℤ) ≤ ((triangular_index_weight_1 m).toNat : ℤ) + 1 := by omega
  exact mul_le_mul (by exact_mod_cast hH) (pow_le_pow_right₀ h1 hE) (by positivity) (by positivity)

private theorem polynomial_matrix_bounds.ideal_morphism_transport {d d' H H' E E' : ℕ} {F : polynomial_index_space_1 g} (hF : polynomial_matrix_bounds M d H E F) (hd : d = d')
    (hH : H = H') (hE : E = E') : polynomial_matrix_bounds M d' H' E' F := by
  subst hd hH hE
  exact hF

private theorem polynomial_matrix_bounds_zero {d H E : ℕ} : polynomial_matrix_bounds M d H E (0 : polynomial_index_space_1 g) := by
  refine ⟨?_, period_degree_zero d, fun m => ⟨0, by simp, by simp⟩⟩
  simpa using defined_over_algebra_map (g := g) (L := ⊤) M (Subfield.zero_mem ⊤)

theorem polynomial_matrix_bounds_one (hM : 0 < M) : polynomial_matrix_bounds M 0 1 0 (1 : polynomial_index_space_1 g) := by
  refine ⟨?_, ?_, fun m => ?_⟩
  · simpa using defined_over_algebra_map (g := g) (L := ⊤) M (Subfield.one_mem ⊤)
  · simpa using constant_has_degree_zero (g := g) 1
  · obtain ⟨w, hw, hb⟩ := exists_residue_sum_with_bounded_coefficients hM (Finset.univ : Finset Unit)
      (fun _ => if m = 0 then 1 else 0) (fun _ => 0)
    refine ⟨w, ?_, hb.trans ?_⟩
    · rw [← hw, fourier_coeff_one hM 0 (fun x => by rw [pow_zero]; rfl) m]
      split_ifs <;> simp
    · split_ifs <;> simp

theorem distinguished_index_polynomial_bounds (hM : 0 < M) : polynomial_matrix_bounds M 1 1 0 (distinguished_polynomial_index g) := by
  refine ⟨distinguished_index_defined_over ⊤ M, period_degree_distinguished_index, fun m => ?_⟩
  obtain ⟨w, hw, hb⟩ := exists_residue_sum_with_bounded_coefficients hM (Finset.univ : Finset Unit)
    (fun _ => if m = 0 then 1 else 0) (fun _ => 0)
  refine ⟨w, ?_, hb.trans ?_⟩
  · rw [← hw, fourier_coeff_one hM 1 (fun x => by rw [pow_one]; rfl) m]
    split_ifs <;> simp
  · split_ifs <;> simp

theorem polynomial_matrix_bounds.add {d H H' E : ℕ} {F G : polynomial_index_space_1 g} (hF : polynomial_matrix_bounds M d H E F) (hG : polynomial_matrix_bounds M d H' E G) :
    polynomial_matrix_bounds M d (H + H') E (F + G) := by
  refine ⟨hF.1.add hG.1, hF.2.1.add hG.2.1, fun m => ?_⟩
  obtain ⟨w, hw, hb⟩ := hF.2.2 m
  obtain ⟨w', hw', hb'⟩ := hG.2.2 m
  refine ⟨w + w', ?_, ?_⟩
  · rw [map_add, hw, hw', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, Int.cast_add]
    ring
  · calc ∑ j, |(w + w') j| ≤ ∑ j, |w j| + ∑ j, |w' j| := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun j _ => abs_add_le _ _
      _ ≤ _ := by
          push_cast
          linarith

theorem polynomial_matrix_bounds.point_condition_zsmul {d H E : ℕ} {F : polynomial_index_space_1 g} (hF : polynomial_matrix_bounds M d H E F) (a : ℤ) :
    polynomial_matrix_bounds M d (a.natAbs * H) E ((a : ℂ) • F) := by
  refine ⟨hF.1.smul (Subfield.mem_top _), hF.2.1.smul _, fun m => ?_⟩
  obtain ⟨w, hw, hb⟩ := hF.2.2 m
  refine ⟨fun j => a * w j, ?_, ?_⟩
  · rw [map_smul, hw, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  · simp_rw [abs_mul]
    rw [← Finset.mul_sum]
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg a)

theorem polynomial_matrix_bounds.matrix_bounds_residue_pow_smul (hM : 0 < M) {d H E : ℕ} {F : polynomial_index_space_1 g} (hF : polynomial_matrix_bounds M d H E F)
    (e : ℕ) : polynomial_matrix_bounds M d H E (residue_character_component M ^ e • F) := by
  refine ⟨hF.1.smul (Subfield.mem_top _), hF.2.1.smul _, fun m => ?_⟩
  obtain ⟨w, hw, hb⟩ := hF.2.2 m
  obtain ⟨w', hw', hb'⟩ := exists_residue_sum_with_bounded_coefficients hM Finset.univ w (fun j => (j : ℕ) + e)
  refine ⟨w', ?_, hb'.trans hb⟩
  rw [map_smul, hw, smul_eq_mul, Finset.mul_sum, ← hw']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring

theorem polynomial_matrix_bounds_sum {ι : Type*} (s : Finset ι) {d E : ℕ} (H : ι → ℕ) (F : ι → polynomial_index_space_1 g)
    (hF : ∀ i ∈ s, polynomial_matrix_bounds M d (H i) E (F i)) : polynomial_matrix_bounds M d (∑ i ∈ s, H i) E (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact polynomial_matrix_bounds_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

theorem polynomial_matrix_bounds.mul (hM : 0 < M) {d d' H H' E E' : ℕ} {F G : polynomial_index_space_1 g} (hF : polynomial_matrix_bounds M d H E F)
    (hG : polynomial_matrix_bounds M d' H' E' G) :
    polynomial_matrix_bounds M (d + d') (2 ^ Fintype.card (upper_triangular_indices g) * H * H') (E + E' + Fintype.card (upper_triangular_indices g))
      (F * G) := by
  classical
  refine ⟨hF.1.mul hG.1, hF.2.1.mul hG.2.1, fun m => ?_⟩
  choose w₁ hw₁ hb₁ using hF.2.2
  choose w₂ hw₂ hb₂ using hG.2.2
  set t := (triangular_index_weight_1 m).toNat with ht
  have htm : triangular_index_weight_1 m ≤ t := Int.self_le_toNat _
  set s := (Fintype.piFinset fun _ : upper_triangular_indices g => Finset.Icc (-(t : ℤ)) t).filter
    (fun m₁ => triangular_exponent_condition m₁ ∧ triangular_exponent_condition (m - m₁)) with hs
  have trace_bound_of_entry_bounds : ∀ m₁, triangular_exponent_condition m₁ → triangular_exponent_condition (m - m₁) →
      triangular_index_weight_1 m₁ ≤ t ∧ triangular_index_weight_1 (m - m₁) ≤ t := by
    intro m₁ h1 h2
    have e1 := triangular_index_weight_nonneg h1
    have e2 := triangular_index_weight_nonneg h2
    have spe_100 := triangular_weight_sub m m₁
    constructor <;> linarith
  have hsub : ∀ m₁, triangular_exponent_condition m₁ → triangular_exponent_condition (m - m₁) → m₁ ∈ s := by
    intro m₁ h1 h2
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun p => Finset.mem_Icc.mpr
      (abs_le.mp (abs_entry_le_triangular_weight_bound h1 (trace_bound_of_entry_bounds m₁ h1 h2).1 p)), h1, h2⟩
  obtain ⟨w, hw, hb⟩ := exists_residue_sum_with_bounded_coefficients hM (s ×ˢ (Finset.univ ×ˢ Finset.univ))
    (fun x => w₁ x.1 x.2.1 * w₂ (m - x.1) x.2.2) (fun x => (x.2.1 : ℕ) + (x.2.2 : ℕ))
  refine ⟨w, ?_, hb.trans ?_⟩
  · rw [triangular_exponent_sub hM hF.1 hG.1 hF.2.1 hG.2.1 m s hsub, ← hw, Finset.sum_product]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.sum_product, hw₁, hw₂, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    push_cast
    ring
  · have hcard : (s.card : ℤ) ≤ (2 * (t : ℤ) + 1) ^ Fintype.card (upper_triangular_indices g) := by
      have h := Finset.card_filter_le (Fintype.piFinset fun _ : upper_triangular_indices g => Finset.Icc (-(t : ℤ)) t)
        (fun m₁ => triangular_exponent_condition m₁ ∧ triangular_exponent_condition (m - m₁))
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc] at h
      have h2 : ((t : ℤ) + 1 - -(t : ℤ)).toNat = 2 * t + 1 := by omega
      rw [h2] at h
      exact_mod_cast h
    calc ∑ x ∈ s ×ˢ (Finset.univ ×ˢ Finset.univ), |w₁ x.1 x.2.1 * w₂ (m - x.1) x.2.2|
        = ∑ m₁ ∈ s, (∑ j, |w₁ m₁ j|) * ∑ k, |w₂ (m - m₁) k| := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun m₁ _ => ?_
          rw [Finset.sum_product, Finset.sum_mul_sum]
          simp only [abs_mul]
      _ ≤ ∑ m₁ ∈ s, ((H : ℤ) * ((t : ℤ) + 1) ^ E) * ((H' : ℤ) * ((t : ℤ) + 1) ^ E') := by
          refine Finset.sum_le_sum fun m₁ hm₁ => ?_
          obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hm₁
          obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := trace_bound_of_entry_bounds m₁ h1 h2
          have e1 : (((triangular_index_weight_1 m₁).toNat : ℤ) + 1) ^ E ≤ ((t : ℤ) + 1) ^ E :=
            pow_le_pow_left₀ (by positivity) (by omega) E
          have e2 : (((triangular_index_weight_1 (m - m₁)).toNat : ℤ) + 1) ^ E' ≤ ((t : ℤ) + 1) ^ E' :=
            pow_le_pow_left₀ (by positivity) (by omega) E'
          refine mul_le_mul ((hb₁ m₁).trans ?_) ((hb₂ _).trans ?_) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (by positivity)
          · exact mul_le_mul_of_nonneg_left e1 (by positivity)
          · exact mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = (s.card : ℤ) * (((H : ℤ) * ((t : ℤ) + 1) ^ E) * ((H' : ℤ) * ((t : ℤ) + 1) ^ E')) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (t : ℤ) + 1) ^ Fintype.card (upper_triangular_indices g) *
            (((H : ℤ) * ((t : ℤ) + 1) ^ E) * ((H' : ℤ) * ((t : ℤ) + 1) ^ E')) := by
          gcongr
      _ ≤ (2 * ((t : ℤ) + 1)) ^ Fintype.card (upper_triangular_indices g) *
            (((H : ℤ) * ((t : ℤ) + 1) ^ E) * ((H' : ℤ) * ((t : ℤ) + 1) ^ E')) := by
          gcongr
          omega
      _ = _ := by
          rw [mul_pow]
          push_cast
          ring

theorem finite_theta_sum_bound (hM : 0 < M) {ι : Type*} (s : Finset ι) (d H E : ι → ℕ) (F : ι → polynomial_index_space_1 g)
    (hF : ∀ i ∈ s, polynomial_matrix_bounds M (d i) (H i) (E i) (F i)) :
    polynomial_matrix_bounds M (∑ i ∈ s, d i) (∏ i ∈ s, 2 ^ Fintype.card (upper_triangular_indices g) * H i)
      (∑ i ∈ s, (E i + Fintype.card (upper_triangular_indices g))) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    exact polynomial_matrix_bounds_one hM
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.prod_insert ha]
    exact ((hF a (Finset.mem_insert_self a s)).mul hM (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))).mono
      le_rfl (by omega)

theorem polynomial_matrix_bounds.pow (hM : 0 < M) {d H E : ℕ} {F : polynomial_index_space_1 g} (hF : polynomial_matrix_bounds M d H E F) (k : ℕ) :
    polynomial_matrix_bounds M (d * k) ((2 ^ Fintype.card (upper_triangular_indices g) * H) ^ k) ((E + Fintype.card (upper_triangular_indices g)) * k)
      (F ^ k) := by
  induction k with
  | zero => simpa using polynomial_matrix_bounds_one (g := g) hM
  | succ k ih =>
    rw [pow_succ]
    exact (ih.mul hM hF).ideal_morphism_transport (by ring) (by ring) (by ring)

end w_arith.AbelianHeights_1.RankOneRootRelations
