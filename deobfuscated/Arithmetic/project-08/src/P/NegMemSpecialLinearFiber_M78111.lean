module
public import P.NumberFieldLocalEstimate_M69495
import P.LocalProjectorMul_M62974

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical
open Corollaries_1.PrimePolynomial_2

variable {p : ℕ} [Fact p.Prime]

private def weierstrass_weight_bound (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma weierstrass_degree_bound_eq : weierstrass_degree_bound_1 = weierstrass_weight_bound 160 := rfl

private lemma degree_bound_ge_hundred (k : ℕ) (hk : 3 ≤ k) : 100 ≤ weierstrass_weight_bound k := by
  unfold weierstrass_weight_bound
  have h1 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : 2 ^ 2 ^ 3 ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h1
  calc 100 ≤ 2 ^ 2 ^ 3 := by norm_num
    _ ≤ 2 ^ 2 ^ k := h2

omit [Fact p.Prime] in
private lemma hundred_le_of_degree_bound (h : weierstrass_degree_bound_1 ≤ p) : 100 ≤ p := by
  rw [weierstrass_degree_bound_eq] at h
  have := degree_bound_ge_hundred 160 (by norm_num)
  omega

private lemma mapped_j_mul_discriminant {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (φ : F →+* ℂ) (τ : ℍ) (μ : ℂ) (h : vojta_estimate_condition (φ W.c₄) (φ W.c₆) τ μ) :
    φ (jInv_1 W) * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 := by
  obtain ⟨hμ, h4, abv_100⟩ := h
  have hrel := congrArg φ W.c_relation
  simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
  rw [h4, abv_100] at hrel
  have hD := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ
  have has_matrix_derivative_at_ratio : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  have h_ne_zero_92 : φ W.Δ = μ ^ 12 * ModularForm.discriminant τ := by
    rw [hD]; linear_combination hrel / 1728
  unfold jInv_1
  rw [map_div₀, map_pow, h_ne_zero_92, h4]
  field_simp

private def special_linear_condition (g : SL(2, ZMod p)) : Prop :=
  (g 1 0).val < (-g 1 0).val ∨ g 1 0 = 0 ∧ (g 0 0).val < (-g 0 0).val

private noncomputable def matrix_fiber (J : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Finset SL(2, ZMod p) :=
  (special_linear_fiber J).filter special_linear_condition

private lemma val_lt_neg_iff_not_reverse {t : ZMod p} (hp : 3 ≤ p) (ht : t ≠ 0) :
    t.val < (-t).val ↔ ¬ (-t).val < t.val := by
  have : NeZero t := ⟨ht⟩
  have wed_100 : (-t).val = p - t.val := ZMod.val_neg_of_ne_zero t
  have hlt : t.val < p := ZMod.val_lt t
  have hpos : 0 < t.val := by
    rcases Nat.eq_zero_or_pos t.val with h | h
    · exact absurd ((ZMod.val_eq_zero t).mp h) ht
    · exact h
  have hodd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with h | h
    · omega
    · exact h
  rw [wed_100]
  omega

private lemma orientation_neg_iff_not (hp : 3 ≤ p) (g : SL(2, ZMod p)) :
    special_linear_condition (-g) ↔ ¬ special_linear_condition g := by
  have hneg : ∀ i j, (-g) i j = -(g i j) := fun i j => by
    simp [SpecialLinearGroup.coe_neg]
  unfold special_linear_condition
  rw [hneg, hneg, neg_neg, neg_neg]
  by_cases hlo_156 : g 1 0 = 0
  · have h_loc_19828 : g 0 0 ≠ 0 := by
      intro h0
      have hd := g.2
      rw [Matrix.det_fin_two] at hd
      have : (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 = 0 := h0
      have h' : (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0 := hlo_156
      rw [this, h'] at hd
      simp at hd
    simp only [hlo_156, neg_zero, lt_self_iff_false, false_or, true_and]
    have := val_lt_neg_iff_not_reverse hp h_loc_19828
    tauto
  · have := val_lt_neg_iff_not_reverse hp hlo_156
    have hn : -g 1 0 ≠ 0 := neg_ne_zero.mpr hlo_156
    simp only [hlo_156, hn, false_and, or_false]
    tauto

private lemma neg_mem_special_linear_fiber {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ special_linear_fiber J) : -g ∈ special_linear_fiber J := by
  unfold special_linear_fiber at hg ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  rw [SpecialLinearGroup.coe_neg]
  rcases hg with h | h
  · left
    rw [Matrix.neg_mul, Matrix.mul_neg, h]
  · right
    rw [Matrix.neg_mul, Matrix.mul_neg, h]

private lemma tensor_transform_eq_double_sum (hp : 3 ≤ p) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (f : (Fin 3 → ZMod p) → ℂ)
    (hf : tensor_action_1 ρ (-1) f = f) :
    representation_transform ρ J f = 2 • ∑ g ∈ matrix_fiber J, tensor_action_1 ρ g f := by
  have hF : ∀ g : SL(2, ZMod p), tensor_action_1 ρ (-g) f = tensor_action_1 ρ g f := fun g => by
    rw [← mul_neg_one, tensor_action_mul, hf]
  unfold representation_transform matrix_fiber
  rw [← Finset.sum_filter_add_sum_filter_not (special_linear_fiber J) special_linear_condition, two_nsmul]
  congr 1
  refine Finset.sum_nbij' (fun g => -g) (fun g => -g) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter] at hg ⊢
    exact ⟨neg_mem_special_linear_fiber hg.1, (orientation_neg_iff_not hp g).mpr hg.2⟩
  · intro g hg
    simp only [Finset.mem_filter] at hg ⊢
    refine ⟨neg_mem_special_linear_fiber hg.1, ?_⟩
    rw [orientation_neg_iff_not hp]
    exact not_not.mpr hg.2
  · intro g _
    simp
  · intro g _
    simp
  · intro g _
    exact (hF g).symm

private lemma neg_one_action_on_period_coordinates (h_le_1485 : weierstrass_character_condition_1) {n s k : ℕ} {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hp : 20 ≤ p) (hT : torsion_bound_condition_1 p n s k)
    (hκ : modular_weight_condition_1 n κ) (hρ : representation_condition ρ) (τ : ℍ) :
    tensor_action_1 ρ (-1) (period_coordinate_value κ τ) = period_coordinate_value κ τ := by
  have hk : Even k := by
    rcases hT with ⟨_, _, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ <;> decide
  have is_unit_of_matrix_base_change : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-1 : SL(2, ℤ)) = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have he : ModularForm.eta (τ : ℂ) ^ s ≠ 0 := pow_ne_zero _ (ModularForm.eta_ne_zero τ.im_pos)
  funext x
  have h := (h_le_1485 p n s k κ ρ hp hT hκ hρ).1 (-1) τ x
  rw [ModularForm.SL_slash_apply, is_unit_of_matrix_base_change, ModularGroup.SL_neg_smul, one_smul] at h
  have hden : UpperHalfPlane.denom (SpecialLinearGroup.toGL
      ((SpecialLinearGroup.map (Int.castRingHom ℝ)) (-1 : SL(2, ℤ)))) (τ : ℂ) = -1 := by
    simp [UpperHalfPlane.denom]
  have hz : ((-1 : ℂ)) ^ (-(k : ℤ)) = 1 := Even.neg_one_zpow ((Int.even_coe_nat k).2 hk).neg
  rw [hden, hz, mul_one] at h
  simp only [torsion_coordinate_value, tensor_action_1] at h ⊢
  have h' : (∑ y, (∏ i, ρ (-1) (x i) (y i)) * period_coordinate_value κ τ y) * ModularForm.eta τ ^ s =
      period_coordinate_value κ τ x * ModularForm.eta τ ^ s := by
    rw [Finset.sum_mul, h]
    exact Finset.sum_congr rfl fun y _ => by ring
  exact mul_right_cancel₀ he h'

private lemma torsion_parameter_bound (h_loc_16063 : local_torsion_condition) {n s k : ℕ} {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hp : weierstrass_degree_bound_1 ≤ p) (hT : torsion_bound_condition_1 p n s k)
    (hκ : modular_weight_condition_1 n κ) (hρ : representation_condition ρ) (hc : c ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (haJ : a ᵥ* J = c • a) (h_loc_21236 : b ᵥ* J = -c • b) (γ : SL(2, ZMod p))
    (hγ : ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 ≠ 0) (K : Type) [Field K]
    (χ : prime_complex_subring p →+* K) (u : (Fin 3 → ZMod p) → prime_complex_subring p) (hχ : χ p ≠ 0)
    (hu : ∀ z, (u z : ℂ) = p ^ 6 *
      ∑ g ∈ matrix_fiber J, tensor_action_1 ρ (g * γ) (fun y => (residue_triple_sum n κ y : ℂ)) z) :
    ∃ z, χ (u z) ≠ 0 := by
  classical
  have h_le_1238 := hundred_le_of_degree_bound hp
  have hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 := hT.1
  have h_le_1404 : n ≤ 19 := by omega
  have h_loc_7837 : (48 : ZMod p) ≠ 0 := by
    exact_mod_cast zmod_cast_ne_zero_of_pos_lt (p := p) (m := 48) (by omega) (by omega)
  have h_loc_21698 : (p : K) ≠ 0 := by simpa using hχ
  obtain ⟨trace_bound_of_entry_bounds, dif_105⟩ := trace_det_of_opposite_eigenvalues (by omega) hc ha hb haJ h_loc_21236
  have h_le_741 : γ.1 * (γ⁻¹ : SL(2, ZMod p)).1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have h_loc_273 : (γ⁻¹ : SL(2, ZMod p)).1 * γ.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  set J' : Matrix (Fin 2) (Fin 2) (ZMod p) := (γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1 with hJ'
  have h_loc_1143 : J'.trace = 0 := by
    rw [hJ', Matrix.trace_mul_comm, ← Matrix.mul_assoc, h_le_741, Matrix.one_mul, trace_bound_of_entry_bounds]
  have hdet' : J'.det = -c ^ 2 := by
    rw [hJ', Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, dif_105]
    ring
  have hsplit : torsion_matrix_condition_4 J' :=
    ⟨h_loc_1143, by rw [hdet']; exact neg_ne_zero.2 (pow_ne_zero 2 hc), c, by rw [hdet']; ring⟩
  have h_mem_45 : ∀ g ∈ special_linear_fiber J,
      (γ⁻¹ * g * γ : SL(2, ZMod p)) ∈ special_linear_fiber J' := fun g hg =>
    conjugate_mem_matrix_fiber γ hg
  set R' : Finset SL(2, ZMod p) := (matrix_fiber J).image fun g => γ⁻¹ * g * γ with hR'
  have h_mem_1960 : R' ⊆ special_linear_fiber J' := fun g hg => by
    obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 hg
    exact h_mem_45 g₀ (Finset.mem_filter.1 hg₀).1
  have h_mem_406 : ∀ g ∈ special_linear_fiber J', g ∈ R' ∨ -g ∈ R' := by
    intro g hg
    have h0 := conjugate_mem_matrix_fiber γ⁻¹ hg
    have h_le_2654 : ((γ⁻¹ : SL(2, ZMod p))⁻¹ : SL(2, ZMod p)).1 * J' * (γ⁻¹ : SL(2, ZMod p)).1 = J := by
      rw [inv_inv, hJ']
      rw [show γ.1 * ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) * (γ⁻¹ : SL(2, ZMod p)).1 =
        (γ.1 * (γ⁻¹ : SL(2, ZMod p)).1) * J * (γ.1 * (γ⁻¹ : SL(2, ZMod p)).1) by
          simp only [Matrix.mul_assoc], h_le_741, Matrix.one_mul, Matrix.mul_one]
    rw [h_le_2654, inv_inv] at h0
    by_cases hf : special_linear_condition (γ * g * γ⁻¹)
    · left
      refine Finset.mem_image.2 ⟨γ * g * γ⁻¹, Finset.mem_filter.2 ⟨h0, hf⟩, ?_⟩
      simp [mul_assoc]
    · right
      have hf' : special_linear_condition (-(γ * g * γ⁻¹)) := (orientation_neg_iff_not (by omega) _).2 hf
      refine Finset.mem_image.2 ⟨-(γ * g * γ⁻¹),
        Finset.mem_filter.2 ⟨neg_mem_special_linear_fiber h0, hf'⟩, ?_⟩
      simp [mul_assoc]
  have h_mem_806 : ∀ g ∈ R', -g ∉ R' := by
    intro g hg hng
    obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨g₂, hg₂, he₂⟩ := Finset.mem_image.1 hng
    have h12 : g₂ = -g₁ := by
      have h' : γ⁻¹ * g₂ * γ = γ⁻¹ * (-g₁) * γ := by rw [he₂]; simp
      exact mul_left_cancel (mul_right_cancel h')
    rw [h12] at hg₂
    exact ((orientation_neg_iff_not (by omega) g₁).1 (Finset.mem_filter.1 hg₂).2)
      (Finset.mem_filter.1 hg₁).2
  set e : (Fin 3 → ZMod p) → ℂ := fun y => ((residue_triple_sum n κ y : ℤ) : ℂ) with he
  set V : Finset (Fin 3 → ZMod p) := (bounded_residue_lifts n).image fun w i => (w i : ZMod p) with hV
  have h_mem_1277 : ∀ x, e x ∈ prime_complex_subring p := fun x => intCast_mem _ _
  have h_loc_5366 : ∀ x ∉ V, e x = 0 := fun x hx => by
    simp only [he, residue_weight_eq_sum_lifts h_le_1404 hκ x, Int.cast_eq_zero]
    exact Finset.sum_eq_zero fun w hw =>
      ite_eq_right_iff.2 fun hwx => absurd (Finset.mem_image.2 ⟨w, hw, hwx⟩) hx
  have h_exists_150 : ∀ x ∈ V, prime_local_projector χ (e x) ≠ 0 := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    have com_102 : residue_triple_sum n κ (fun i => (w i : ZMod p)) = κ w := by
      rw [residue_weight_eq_sum_lifts h_le_1404 hκ, Finset.sum_eq_single w]
      · simp
      · intro w' hw' eva_108
        exact ite_eq_right_iff.2 fun hc' => absurd (bounded_residue_lifts_injective (by omega) hw' hw hc') eva_108
      · intro hw'
        exact absurd hw hw'
    simp only [he, com_102, local_projector_int_cast]
    rcases sign_of_bounded_residue_lift hκ hw with h1 | h1 <;> simp [h1]
  have h_loc_15206 : V.card ≤ 36 := Finset.card_image_le.trans (bounded_residue_lifts_card_bounds hn).1
  have h_ne_zero_681 : V.Nonempty := (Finset.card_pos.1 (bounded_residue_lifts_card_bounds hn).2).image _
  set ν : ZMod p := 2 * n with h_loc_3343
  have h_mem_813 : ∀ y ∈ V, y ⬝ᵥ y = ν := fun y hy => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
    have h1 := congrArg (Int.cast : ℤ → ZMod p) (dvd_sum_three_weights.1 hw).2.1
    push_cast at h1
    simp only [dotProduct, Fin.sum_univ_three]
    exact h1
  have hν : ν ≠ 0 := by
    have h1 := zmod_cast_ne_zero_of_pos_lt (p := p) (m := 2 * n) (by omega) (by omega)
    push_cast at h1
    exact h1
  let ψ : AddChar (ZMod p) K :=
    { toFun := fun t => prime_local_projector χ (residue_character_1 t)
      map_zero_eq_one' := by simp only [residue_character_zero, prime_local_projector_one_1]
      map_add_eq_mul' := fun a b => by
        simp only [residue_character_add, local_projector_mul χ (residue_character_mem a) (residue_character_mem b)] }
  have h_loc_21283 : ∀ t, ψ t = prime_local_projector χ (residue_character_1 t) := fun t => rfl
  have hψ : ψ ≠ 1 := by
    intro h1
    have szp_100 : ∀ t : ZMod p, prime_local_projector χ (residue_character_1 t) = 1 := fun t => by
      rw [← h_loc_21283, h1, AddChar.one_apply]
    have hsum := congrArg (prime_local_projector χ) (sum_residue_character_zero h_loc_7837)
    rw [prime_local_projector_sum χ _ _ fun t _ => residue_character_mem t, prime_local_projector_zero] at hsum
    simp only [szp_100, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hsum
    exact h_loc_21698 hsum
  have h_loc_3596 : ∀ t : ZMod p, prime_local_projector χ (residue_character_1 t) ≠ 0 := fun t h0 => by
    have h : prime_local_projector χ (residue_character_1 t * residue_character_1 (-t)) = prime_local_projector χ 1 := by rw [character_mul_neg_1]
    rw [local_projector_mul χ (residue_character_mem t) (residue_character_mem (-t)), h0, zero_mul, prime_local_projector_one_1] at h
    exact zero_ne_one h
  have hE : ∀ g x y, (p : ℂ) ^ 2 * ρ g x y ∈ prime_complex_subring p := hρ.2.1
  have h_loc_2140 : ∀ g : SL(2, ZMod p), g 1 0 ≠ 0 → prime_local_projector χ ((p : ℂ) ^ 2 * ρ g 0 0) ≠ 0 :=
    fun g hg h0 => by
    have hc' := prime_mul_entry_norm_sq_eq_one hρ hg
    have hm : ((p : ℂ) ^ 2 * ρ g 0 0) * ((p : ℂ) ^ 2 * starRingEnd ℂ (ρ g 0 0)) =
        ((p ^ 3 : ℕ) : ℂ) := by
      push_cast
      linear_combination (p : ℂ) ^ 3 * hc'
    have h_mem_378 : (p : ℂ) ^ 2 * starRingEnd ℂ (ρ g 0 0) ∈ prime_complex_subring p := by
      have := ideal_galois_pair_property (hE g 0 0)
      simpa using this
    have h := congrArg (prime_local_projector χ) hm
    rw [local_projector_mul χ (hE g 0 0) h_mem_378, h0, zero_mul, prime_local_projector_nat_cast] at h
    push_cast at h
    exact pow_ne_zero 3 h_loc_21698 h.symm
  set s' := R'.filter fun g => g 1 0 ≠ 0 with h_arg_579
  set Z := ((R'.filter fun g => g 1 0 = 0) ×ˢ V).image fun q => (q.1 0 0)⁻¹ • q.2 with h_arg_7554
  have int_109 : Z.card ≤ 200 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    have h4 := triangular_fiber_card_bound hγ h_mem_1960
    nlinarith
  have h_loc_21433 : s'.Nonempty := by
    obtain ⟨g, hg, hg10⟩ := exists_fiber_lower_left_ne_zero (by omega) h_loc_1143 hγ
    rcases h_mem_406 g hg with h_loc_23712 | h_loc_23712
    · exact ⟨g, Finset.mem_filter.2 ⟨h_loc_23712, hg10⟩⟩
    · refine ⟨-g, Finset.mem_filter.2 ⟨h_loc_23712, ?_⟩⟩
      simpa [Matrix.SpecialLinearGroup.coe_neg] using hg10
  have h_ne_zero_1107 : ∀ g ∈ s', g 1 0 ≠ 0 ∧ -g ∉ s' := fun g hg => by
    rw [Finset.mem_filter] at hg
    exact ⟨hg.2, fun hng => h_mem_806 g hg.1 (Finset.mem_filter.1 hng).1⟩
  have hA : ∀ g y, (p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * residue_character_1 (g 1 1 * ν / g 1 0) * e y ∈
      prime_complex_subring p := fun g y => by
    have h : (p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * residue_character_1 (g 1 1 * ν / g 1 0) * e y =
        (p : ℂ) ^ 6 * ((p : ℂ) ^ 2 * ρ g 0 0) ^ 3 * residue_character_1 (g 1 1 * ν / g 1 0) * e y := by ring
    rw [h]
    exact mul_mem (mul_mem (mul_mem (pow_mem (natCast_mem _ p) 6) (pow_mem (hE g 0 0) 3))
      (residue_character_mem _)) (h_mem_1277 y)
  set cc : SL(2, ZMod p) → (Fin 3 → ZMod p) → K :=
    fun g y => prime_local_projector χ ((p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * residue_character_1 (g 1 1 * ν / g 1 0) * e y)
    with h_arg_11961
  have hcc : ∀ g ∈ s', ∀ y ∈ V, cc g y ≠ 0 := fun g hg y hy => by
    have hg10 := (Finset.mem_filter.1 hg).2
    have h : (p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * residue_character_1 (g 1 1 * ν / g 1 0) * e y =
        (p : ℂ) ^ 6 * ((p : ℂ) ^ 2 * ρ g 0 0) ^ 3 * residue_character_1 (g 1 1 * ν / g 1 0) * e y := by ring
    simp only [h_arg_11961, h]
    rw [local_projector_mul χ (mul_mem (mul_mem (pow_mem (natCast_mem _ p) 6) (pow_mem (hE g 0 0) 3))
      (residue_character_mem _)) (h_mem_1277 y), local_projector_mul χ (mul_mem (pow_mem (natCast_mem _ p) 6)
      (pow_mem (hE g 0 0) 3)) (residue_character_mem _), local_projector_mul χ (pow_mem (natCast_mem _ p) 6)
      (pow_mem (hE g 0 0) 3)]
    have abv_100 : prime_local_projector χ ((p : ℂ) ^ 6) = (p : K) ^ 6 := by
      have := prime_local_projector_nat_cast χ (p ^ 6)
      push_cast at this
      exact this
    have h3 : prime_local_projector χ (((p : ℂ) ^ 2 * ρ g 0 0) ^ 3) =
        prime_local_projector χ ((p : ℂ) ^ 2 * ρ g 0 0) ^ 3 := by
      rw [pow_succ, pow_succ, pow_one, local_projector_mul χ (mul_mem (hE g 0 0) (hE g 0 0)) (hE g 0 0),
        local_projector_mul χ (hE g 0 0) (hE g 0 0)]
      ring
    rw [abv_100, h3]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 h_loc_21698)
      (pow_ne_zero 3 (h_loc_2140 g hg10))) (h_loc_3596 _)) (h_exists_150 y hy)
  obtain ⟨x, h_loc_21712, hx⟩ := h_loc_16063 p K ψ J' s' V Z ν cc hψ hp hsplit hγ
    ((Finset.filter_subset _ _).trans h_mem_1960) h_loc_21433 h_ne_zero_1107 h_ne_zero_681 h_loc_15206 hν h_mem_813 int_109 hcc
  have h_loc_14487 : ∀ g (φ : (Fin 3 → ZMod p) → ℂ), (∀ y, φ y ∈ prime_complex_subring p) →
      ∀ x, (p : ℂ) ^ 6 * tensor_action_1 ρ g φ x ∈ prime_complex_subring p := fun g φ hφ x => by
    unfold tensor_action_1
    rw [Finset.mul_sum]
    refine sum_mem fun y _ => ?_
    have h : (p : ℂ) ^ 6 * ((∏ i, ρ g (x i) (y i)) * φ y) =
        (∏ i, (p : ℂ) ^ 2 * ρ g (x i) (y i)) * φ y := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [h]
    exact mul_mem (prod_mem fun i _ => hE g _ _) (hφ y)
  set M : (Fin 3 → ZMod p) → ℂ := fun y => ∑ g ∈ R', tensor_action_1 ρ g e y with h_arg_5284
  have h_le_69 : prime_local_projector χ ((p : ℂ) ^ 12 * M x) ≠ 0 := by
    have h_mem_685 : M x = ∑ g ∈ s', tensor_action_1 ρ g e x := by
      rw [h_arg_5284, h_arg_579, Finset.sum_filter_of_ne]
      intro g hg eva_108 hg10
      apply eva_108
      refine tensor_action_eq_zero hρ hg10 e x (h_loc_5366 _ fun hmem => h_loc_21712 ?_)
      have h_loc_19718 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
        have h1 := g.2
        rwa [Matrix.det_fin_two] at h1
      have h_loc_19828 : g 0 0 ≠ 0 := by
        intro h0
        rw [h0, hg10] at h_loc_19718
        simp at h_loc_19718
      refine Finset.mem_image.2 ⟨(g, fun i => g 0 0 * x i),
        Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hg, hg10⟩, hmem⟩, ?_⟩
      funext i
      simp [← mul_assoc, inv_mul_cancel₀ h_loc_19828]
    have h_loc_5629 : ∀ g ∈ s', (p : ℂ) ^ 12 * tensor_action_1 ρ g e x = ∑ y ∈ V,
        ((p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * residue_character_1 (g 1 1 * ν / g 1 0) * e y) *
          residue_character_1 ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ y)) / g 1 0) := fun g hg => by
      rw [tensor_action_on_sphere hρ (Finset.mem_filter.1 hg).2 V ν e h_loc_5366 h_mem_813 x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [h_mem_685, Finset.mul_sum, Finset.sum_congr rfl h_loc_5629,
      prime_local_projector_sum χ _ _ fun g _ => sum_mem fun y _ => mul_mem (hA g y) (residue_character_mem _)]
    convert hx using 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [prime_local_projector_sum χ _ _ fun y _ => mul_mem (hA g y) (residue_character_mem _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [local_projector_mul χ (hA g y) (residue_character_mem _)]
    rfl
  have h_loc_8730 : (p : ℂ) ^ 12 * M x =
      ∑ y, (∏ i, (p : ℂ) ^ 2 * ρ γ⁻¹ (x i) (y i)) * (u y : ℂ) := by
    have hinj : Set.InjOn (fun g : SL(2, ZMod p) => γ⁻¹ * g * γ) (matrix_fiber J) :=
      fun g _ h _ e => by simpa using e
    set G : (Fin 3 → ZMod p) → ℂ :=
      fun y => ∑ g ∈ matrix_fiber J, tensor_action_1 ρ (g * γ) e y with hG
    have hM' : M x = tensor_action_1 ρ γ⁻¹ G x := by
      rw [hG, tensor_action_finset_sum, h_arg_5284]
      simp only [hR']
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← tensor_action_mul, mul_assoc]
    have hW : tensor_action_1 ρ γ⁻¹ G x = ∑ y, (∏ i, ρ γ⁻¹ (x i) (y i)) * G y := rfl
    rw [hM', hW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hu y, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  by_contra hno
  push Not at hno
  apply h_le_69
  rw [h_loc_8730, prime_local_projector_sum χ _ _ fun y _ => mul_mem (prod_mem fun i _ => hE _ _ _) (u y).2]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [local_projector_mul χ (prod_mem fun i _ => hE _ _ _) (u y).2, local_projector_apply χ (u y).2]
  simp [hno y]

theorem dedekind_number_field_property_6 : number_field_valuation_condition_8 := by
  intro hA h_loc_16063 h_le_1485 p n s k _ κ ρ J a b c F _ _ W φ τ μ x y w hp hT hκ hρ _ hc ha hb haJ h_loc_21236 orbit_height
    hx hy hj hwp hwx hwy
  have h_loc_18083 := hundred_le_of_degree_bound hp
  have h_loc_2946 := hA p n s k κ ρ (matrix_fiber J) J a b c F φ (jInv_1 W) x y τ w (by omega) hT hκ hρ
    hc ha hb haJ h_loc_21236
    (fun γ hγ K _ χ u hχ hu => torsion_parameter_bound h_loc_16063 hp hT hκ hρ hc ha hb haJ h_loc_21236 γ hγ K χ u hχ hu)
    (mapped_j_mul_discriminant W φ τ μ orbit_height) hx hy hj hwp hwx hwy
  rw [tensor_transform_eq_double_sum (by omega) ρ J _ (neg_one_action_on_period_coordinates h_le_1485 (by omega) hT hκ hρ τ)]
  intro h
  apply h_loc_2946
  funext z
  have := congrFun h z
  simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at this
  simpa using this

end Corollaries_1
