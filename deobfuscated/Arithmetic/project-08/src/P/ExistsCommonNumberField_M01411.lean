module
public import P.ModularResidueValue_M31420
public import P.AdicClosureAbsEqSpectralNorm_M30579
public import P.AbsAddEqLeftOfLt_M16413
public import P.ExistsLocalUniformCrt_M35857

@[expose] public section

namespace Corollaries_1
namespace integral_weierstrass_model
open IsDedekindDomain NumberField WeierstrassCurve Module Matrix
open scoped Classical

private def plucker_coordinates {p : ℕ} (x y : Fin 2 → ZMod p) : ZMod p := x 0 * y 1 - x 1 * y 0

private theorem map_zmod_smul_eq_val_smul {p : ℕ} [Fact p.Prime] (f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (k : ZMod p) (x : Fin 2 → ZMod p) : f (k • x) = k • f x := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective k
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

private theorem plucker_basis_expansion {p : ℕ} [Fact p.Prime] {a b : Fin 2 → ZMod p} (h : plucker_coordinates a b ≠ 0)
    (x : Fin 2 → ZMod p) :
    x = (plucker_coordinates x b / plucker_coordinates a b) • a + (plucker_coordinates a x / plucker_coordinates a b) • b := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
  fin_cases i <;> simp [plucker_coordinates] <;> ring

private theorem exists_smul_of_plucker_zero {p : ℕ} [Fact p.Prime] {a y : Fin 2 → ZMod p} (ha : a ≠ 0)
    (h : plucker_coordinates a y = 0) : ∃ μ : ZMod p, y = μ • a := by
  unfold plucker_coordinates at h
  by_cases h0 : a 0 = 0
  · have h1 : a 1 ≠ 0 := by
      intro h1; apply ha; funext i; fin_cases i <;> simp [h0, h1]
    refine ⟨y 1 / a 1, ?_⟩
    funext i; fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, h0, mul_zero]
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h1
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ h1]
  · refine ⟨y 0 / a 0, ?_⟩
    funext i; fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ h0]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff h0]; linear_combination h

private theorem vec_mul_sq_of_trace_zero {p : ℕ} (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (trace_bound_of_entry_bounds : J.trace = 0) (x : Fin 2 → ZMod p) : (x ᵥ* J) ᵥ* J = (-J.det) • x := by
  rw [Matrix.trace_fin_two] at trace_bound_of_entry_bounds
  funext i; fin_cases i
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
    linear_combination (x 1 * J 1 0 + x 0 * J 0 0) * trace_bound_of_entry_bounds
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
    linear_combination (x 0 * J 0 1 + x 1 * J 1 1) * trace_bound_of_entry_bounds

private theorem plucker_matrix_action_ne_zero {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (blo_104 : zmod_two_by_two_matrix_condition J) {x : Fin 2 → ZMod p} (hx : x ≠ 0) : plucker_coordinates x (x ᵥ* J) ≠ 0 := by
  intro h
  obtain ⟨μ, hμ⟩ := exists_smul_of_plucker_zero hx h
  have h2 := vec_mul_sq_of_trace_zero J blo_104.1 x
  rw [hμ, Matrix.smul_vecMul, hμ, smul_smul] at h2
  have h3 : (μ * μ + J.det) • x = 0 := by
    rw [add_smul, h2]; simp
  rcases smul_eq_zero.mp h3 with h4 | h4
  · exact blo_104.2 μ (by linear_combination h4)
  · exact hx h4

private theorem plucker_coordinates_vec_mul {p : ℕ} (x y : Fin 2 → ZMod p) (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    plucker_coordinates (x ᵥ* M) (y ᵥ* M) = plucker_coordinates x y * M.det := by
  simp [plucker_coordinates, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring

private theorem exists_plucker_multiplier {p : ℕ} [Fact p.Prime] (h : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (hinj : Function.Injective h) : ∃ δ : ZMod p, δ ≠ 0 ∧ ∀ x y, plucker_coordinates (h x) (h y) = δ * plucker_coordinates x y := by
  set e₀ : Fin 2 → ZMod p := ![1, 0]
  set e₁ : Fin 2 → ZMod p := ![0, 1]
  have hx : ∀ x : Fin 2 → ZMod p, h x = x 0 • h e₀ + x 1 • h e₁ := by
    intro x
    have : x = x 0 • e₀ + x 1 • e₁ := by funext i; fin_cases i <;> simp [e₀, e₁]
    conv_lhs => rw [this]
    rw [map_add, map_zmod_smul_eq_val_smul, map_zmod_smul_eq_val_smul]
  refine ⟨plucker_coordinates (h e₀) (h e₁), ?_, ?_⟩
  · intro h0
    have eva_108 : h e₀ ≠ 0 := by
      intro h1
      have := hinj (h1.trans (map_zero h).symm)
      have := congrFun this 0
      simp [e₀] at this
    obtain ⟨μ, hμ⟩ := exists_smul_of_plucker_zero eva_108 h0
    rw [← map_zmod_smul_eq_val_smul] at hμ
    have := congrFun (hinj hμ) 1
    simp [e₀, e₁] at this
  · intro x y
    rw [hx x, hx y]
    simp only [plucker_coordinates, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private theorem subgroup_action_of_intertwining {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (blo_104 : zmod_two_by_two_matrix_condition J) (f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p)) (s : ℤˣ)
    (h_ne_zero_517 : ∀ a, f (a ᵥ* J) = (s : ℤ) • (f a ᵥ* J)) (S : AddSubgroup (Fin 2 → ZMod p)) (hS : S ≠ ⊤)
    (bracket_cartan_lowering : ∀ a ∈ S, f a ∈ S) (projection_intertwines_matrix : ∀ a, f a - a ∈ S ∨ f a + a ∈ S) (t : ZMod p)
    (ht : ∀ a b, plucker_coordinates (f a) (f b) = t * plucker_coordinates a b) : t = 1 ∨ t = -1 := by
  have eval2_smul_of_is_homogeneous : ∀ (k : ZMod p) (a : Fin 2 → ZMod p), a ∈ S → k • a ∈ S := by
    intro k a ha
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective k
    rw [Nat.cast_smul_eq_nsmul]; exact S.nsmul_mem ha n
  have htop : ∀ a b, a ∈ S → b ∈ S → plucker_coordinates a b = 0 := by
    intro a b ha hb
    by_contra h
    apply hS
    rw [eq_top_iff]
    intro x _
    rw [plucker_basis_expansion h x]
    exact S.add_mem (eval2_smul_of_is_homogeneous _ _ ha) (eval2_smul_of_is_homogeneous _ _ hb)
  obtain ⟨c, hc, μ, hμ, h_loc_5765⟩ : ∃ c : Fin 2 → ZMod p, c ≠ 0 ∧ ∃ μ : ZMod p, f c = μ • c ∧
      ∀ k : ZMod p, k • (c ᵥ* J) ∈ S → k = 0 := by
    by_cases hS0 : ∃ c ∈ S, c ≠ 0
    · obtain ⟨c, h_mem_621, hc⟩ := hS0
      obtain ⟨μ, hμ⟩ := exists_smul_of_plucker_zero hc (htop c (f c) h_mem_621 (bracket_cartan_lowering c h_mem_621))
      refine ⟨c, hc, μ, hμ, fun k hk => ?_⟩
      by_contra matrix_comparison_of_local_data
      have : c ᵥ* J ∈ S := by
        have := eval2_smul_of_is_homogeneous k⁻¹ _ hk
        rwa [smul_smul, inv_mul_cancel₀ matrix_comparison_of_local_data, one_smul] at this
      exact plucker_matrix_action_ne_zero blo_104 hc (htop c _ h_mem_621 this)
    · push Not at hS0
      have hc : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := by
        intro h; have := congrFun h 0; simp at this
      have hd : (![1, 0] : Fin 2 → ZMod p) ᵥ* J ≠ 0 := by
        intro h; apply plucker_matrix_action_ne_zero blo_104 hc; rw [h]; simp [plucker_coordinates]
      refine ⟨![1, 0], hc, ?_⟩
      rcases projection_intertwines_matrix ![1, 0] with h | h
      · refine ⟨1, ?_, ?_⟩
        · have := hS0 _ h; rw [one_smul]; exact sub_eq_zero.mp this
        · intro k hk; have := hS0 _ hk; exact (smul_eq_zero.mp this).resolve_right hd
      · refine ⟨-1, ?_, ?_⟩
        · have := hS0 _ h; rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left this
        · intro k hk; have := hS0 _ hk; exact (smul_eq_zero.mp this).resolve_right hd
  set d := c ᵥ* J with hd
  set σ : ZMod p := ((s : ℤ) : ZMod p) * μ
  have hfd : f d = σ • d := by
    rw [hd, h_ne_zero_517, hμ, Matrix.smul_vecMul, ← Int.cast_smul_eq_zsmul (ZMod p), smul_smul]
  have hσ : σ = 1 ∨ σ = -1 := by
    rcases projection_intertwines_matrix d with h | h
    · left
      have : (σ - 1) • d ∈ S := by rwa [sub_smul, one_smul, ← hfd]
      exact sub_eq_zero.mp (h_loc_5765 _ this)
    · right
      have : (σ + 1) • d ∈ S := by rwa [add_smul, one_smul, ← hfd]
      exact eq_neg_of_add_eq_zero_left (h_loc_5765 _ this)
  have hcd := plucker_matrix_action_ne_zero blo_104 hc
  have htμ : t = μ * σ := by
    have := ht c d
    rw [hμ, hfd] at this
    unfold plucker_coordinates at this hcd
    simp only [Pi.smul_apply, smul_eq_mul] at this
    apply mul_right_cancel₀ hcd
    linear_combination -this
  have det_eq_weight_two_minor : ((s : ℤ) : ZMod p) * ((s : ℤ) : ZMod p) = 1 := by
    rcases Int.units_eq_one_or s with h | h <;> simp [h]
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> simp [h]
  have h_le_8774 : μ * μ = 1 := by
    have : σ * σ = (((s : ℤ) : ZMod p) * ((s : ℤ) : ZMod p)) * (μ * μ) := by simp only [σ]; ring
    rw [det_eq_weight_two_minor, one_mul, hσ2] at this; exact this.symm
  have : t = (s : ℤ) := by
    rw [htμ]; simp only [σ]; linear_combination ((s : ℤ) : ZMod p) * h_le_8774
  rcases Int.units_eq_one_or s with h | h <;> simp [h] at this <;> simp [this]


private theorem plucker_scaled_vec_mul {p : ℕ} (t : ZMod p) (x y : Fin 2 → ZMod p)
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    plucker_coordinates (![x 0, t * x 1] ᵥ* M) (![y 0, t * y 1] ᵥ* M) = t * plucker_coordinates x y * M.det := by
  simp [plucker_coordinates, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring

private theorem exists_common_number_field {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G]
    (e₁ : (Fin 2 → ZMod p) →+ G) (h₁ : Function.Injective e₁)
    (h₁' : ∀ T : G, p • T = 0 → T ∈ e₁.range) (e₂ : (Fin 2 → ZMod p) →+ G) (φ : G →+ G) :
    ∃ f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p), ∀ a, e₁ (f a) = φ (e₂ a) := by
  have hmem : ∀ a, ∃ b, e₁ b = φ (e₂ a) := by
    intro a
    apply h₁'
    have : p • a = 0 := by funext i; simp
    rw [← map_nsmul, ← map_nsmul, this, map_zero, map_zero]
  choose g hg using hmem
  refine ⟨{ toFun := g, map_zero' := h₁ ?_, map_add' := fun a b => h₁ ?_ }, hg⟩
  · rw [hg, map_zero, map_zero, map_zero]
  · rw [hg, map_add e₂, map_add φ, map_add e₁, hg, hg]

private theorem exists_torsion_bound_parameters (p : ℕ) (hp : p.Prime) (h_le_6587 : 20 ≤ p) :
    ∃ n s k, torsion_bound_condition_1 p n s k := by
  have h2 : p % 2 = 1 := by
    by_contra h
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  unfold torsion_bound_condition_1
  have h_loc_9582 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have h_loc_24669 : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h_loc_24669 with h_loc_24669 | h_loc_24669
  · rcases h_loc_9582 with h_loc_9582 | h_loc_9582 | h_loc_9582 | h_loc_9582
    · exact ⟨7, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨13, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨19, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨1, 17, 10, by omega, by omega, by omega⟩
  · rcases h_loc_9582 with h_loc_9582 | h_loc_9582 | h_loc_9582 | h_loc_9582
    · exact ⟨7, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨13, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨19, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨1, 1, 2, by omega, by omega, by omega⟩

section Loop

variable {K : Type} [Field K] (v : AbsoluteValue K ℝ) (AffineLieDomainMap : WeierstrassCurve K)

private theorem local_height_zero_1 (h : absolute_value_weierstrass_curve_condition v AffineLieDomainMap) : local_point_height v AffineLieDomainMap 0 = 1 := by
  have : √(v AffineLieDomainMap.b₈) ≤ 1 := Real.sqrt_le_one.mpr h.2.2.2.1.le
  simp [local_point_height, this]

private theorem local_height_bounds_1 (h : absolute_value_weierstrass_curve_condition v AffineLieDomainMap) (P : AffineLieDomainMap.toAffine.Point) :
    √(v AffineLieDomainMap.b₈) ≤ local_point_height v AffineLieDomainMap P ∧ local_point_height v AffineLieDomainMap P ≤ 1 ∧ 0 < local_point_height v AffineLieDomainMap P := by
  have h_loc_9582 : 0 < v AffineLieDomainMap.b₈ := (v.pos_iff).mpr h.2.2.2.2
  have hs : √(v AffineLieDomainMap.b₈) ≤ 1 := Real.sqrt_le_one.mpr h.2.2.2.1.le
  refine ⟨le_max_right _ _, max_le (min_le_right _ _) hs, ?_⟩
  exact (Real.sqrt_pos.mpr h_loc_9582).trans_le (le_max_right _ _)

variable (hL : serre_uniformity_4) (wed_100 : IsNonarchimedean v) (h : absolute_value_weierstrass_curve_condition v AffineLieDomainMap)
include hL wed_100 h

private theorem local_height_add_eq (P Q : AffineLieDomainMap.toAffine.Point) (hQ : local_point_height v AffineLieDomainMap Q = 1) :
    local_point_height v AffineLieDomainMap (P + Q) = local_point_height v AffineLieDomainMap P := by
  obtain ⟨hs, hs1, hs0⟩ := local_height_bounds_1 v AffineLieDomainMap h P
  have h_loc_11455 := hL K v AffineLieDomainMap wed_100 h P Q _ 1 rfl hQ.symm
  have h_loc_9582 : v AffineLieDomainMap.b₈ / (local_point_height v AffineLieDomainMap P * 1) ≤ local_point_height v AffineLieDomainMap P * 1 := by
    rw [mul_one, div_le_iff₀ hs0]
    have := mul_le_mul hs hs (Real.sqrt_nonneg _) hs0.le
    rwa [Real.mul_self_sqrt (v.nonneg _)] at this
  rw [min_eq_left hs1, max_eq_right hs1, div_one, max_eq_left h_loc_9582, mul_one] at h_loc_11455
  have hm : local_point_height v AffineLieDomainMap (P + Q) ∈
      ({local_point_height v AffineLieDomainMap (P + Q), local_point_height v AffineLieDomainMap (P - Q)} : Multiset ℝ) := by simp
  rw [h_loc_11455] at hm
  simpa using hm

private theorem local_point_height_neg (Q : AffineLieDomainMap.toAffine.Point) :
    local_point_height v AffineLieDomainMap (-Q) = local_point_height v AffineLieDomainMap Q := by
  obtain ⟨hs, hs1, hs0⟩ := local_height_bounds_1 v AffineLieDomainMap h Q
  have h_loc_11455 := hL K v AffineLieDomainMap wed_100 h 0 Q 1 _ (local_height_zero_1 v AffineLieDomainMap h).symm rfl
  have h_loc_9582 : v AffineLieDomainMap.b₈ / (1 * local_point_height v AffineLieDomainMap Q) ≤ 1 * local_point_height v AffineLieDomainMap Q := by
    rw [one_mul, div_le_iff₀ hs0]
    have := mul_le_mul hs hs (Real.sqrt_nonneg _) hs0.le
    rwa [Real.mul_self_sqrt (v.nonneg _)] at this
  rw [min_eq_right hs1, max_eq_left hs1, div_one, max_eq_left h_loc_9582, one_mul] at h_loc_11455
  have hm : local_point_height v AffineLieDomainMap (0 - Q) ∈
      ({local_point_height v AffineLieDomainMap (0 + Q), local_point_height v AffineLieDomainMap (0 - Q)} : Multiset ℝ) := by simp
  rw [h_loc_11455] at hm
  simpa using hm

private theorem local_height_add_or_sub_eq_one (P Q : AffineLieDomainMap.toAffine.Point) (hPQ : local_point_height v AffineLieDomainMap P = local_point_height v AffineLieDomainMap Q) :
    local_point_height v AffineLieDomainMap (P + Q) = 1 ∨ local_point_height v AffineLieDomainMap (P - Q) = 1 := by
  obtain ⟨-, -, hs0⟩ := local_height_bounds_1 v AffineLieDomainMap h P
  have h_loc_11455 := hL K v AffineLieDomainMap wed_100 h P Q _ _ rfl rfl
  rw [← hPQ, min_self, max_self, div_self hs0.ne'] at h_loc_11455
  have hm : (1 : ℝ) ∈ ({1, max (local_point_height v AffineLieDomainMap P * local_point_height v AffineLieDomainMap P)
      (v AffineLieDomainMap.b₈ / (local_point_height v AffineLieDomainMap P * local_point_height v AffineLieDomainMap P))} : Multiset ℝ) := by simp
  rw [← h_loc_11455] at hm
  simp at hm
  rcases hm with hm | hm
  · exact Or.inl hm.symm
  · exact Or.inr hm.symm

end Loop

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem galois_action_x_rep (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : weierstrass_representation_space W) :
    (galois_action_on_points W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero =>
    rw [show (Affine.Point.zero : weierstrass_representation_space W) = 0 from rfl, map_zero]
    simp
  | some h => simp [galois_action_on_points, WeierstrassCurve.Affine.Point.map_some]

end integral_weierstrass_model

open IsDedekindDomain NumberField WeierstrassCurve Module Matrix
open scoped Classical

open integral_weierstrass_model in
theorem integral_weierstrass_model_exists : integral_weierstrass_model := by
  intro hL h_subset_27 h_loc_17789 h_loc_22745 h_arg_3568 h_arg_8610 hMod F _ _ W p w hΔ hp h_le_7115 hd hN hw
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h_lt_466 : 0 < finite_place_order w (p : F) := by
    have h1 : w.valuation F (p : F) ≠ 0 := by simpa using hp0
    have h2 := hw
    rw [← WithZero.exp_log h1, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h2
    unfold finite_place_order; omega
  have hp1 : (0 : ℤ) ≤ (p : ℤ) ^ 2 - 1 := by nlinarith [hp.one_lt]
  by_cases hj : 0 ≤ finite_place_order w (jInv_1 W)
  · nlinarith
  push Not at hj
  obtain ⟨v, wed_100, h_loc_12629, h_loc_2301⟩ := WeierstrassReduction_2.exists_nonarchimedean_extension_4 w p hp hw
  set N : ℝ := (Ideal.absNorm w.asIdeal : ℝ) with h_loc_22791
  have hN1 : 1 < N := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm w
    rw [h_loc_22791]; exact_mod_cast this
  have hj0 : jInv_1 W ≠ 0 := by
    intro h; rw [h] at hj; simp [finite_place_order] at hj
  have h_loc_9170 : v (algebraMap F _ (jInv_1 W)) = N ^ (-finite_place_order w (jInv_1 W)) := h_loc_12629 _ hj0
  have hvp : v (p : AlgebraicClosure F) = N ^ (-finite_place_order w (p : F)) := by
    rw [← h_loc_12629 _ hp0, map_natCast (algebraMap F (AlgebraicClosure F))]
  have h_lt_309 : 1 < v (algebraMap F _ (jInv_1 W)) := by rw [h_loc_9170]; exact one_lt_zpow₀ hN1 (by omega)
  by_contra hcon
  push Not at hcon
  obtain ⟨eventually_zero_of_wronskian_eq_zero, mem_subfield_of_algebraic_sequence, r, h_ne_zero_829, hu2, ind_103, h_loc_20886, e, he⟩ := WeierstrassDiscriminant.exists_local_uniform_crt h_subset_27 v wed_100 W hΔ h_lt_309
  have hoff : ∃ T : weierstrass_representation_space eventually_zero_of_wronskian_eq_zero, p • T = 0 ∧
      local_point_height v (eventually_zero_of_wronskian_eq_zero.baseChange (AlgebraicClosure F)) T ≠ 1 := by
    by_contra szp_100
    push Not at szp_100
    have h := WeierstrassReduction_1.uniformity_of_serre_question h_loc_17789 v wed_100 eventually_zero_of_wronskian_eq_zero h_ne_zero_829 ind_103 p (by omega) szp_100
    have h_loc_17330 : v (algebraMap F (AlgebraicClosure F) eventually_zero_of_wronskian_eq_zero.Δ) = N ^ (finite_place_order w (jInv_1 W)) := by
      rw [eq_inv_of_mul_eq_one_left h_loc_20886, h_loc_9170, _root_.zpow_neg, inv_inv]
    rw [hvp, h_loc_17330, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul,
      zpow_le_zpow_iff_right₀ hN1] at h
    have e1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have e2 : ((p ^ 2 - 1 : ℕ) : ℤ) = (p : ℤ) ^ 2 - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)]; simp
    push_cast [Nat.cast_mul, e1, e2] at h
    have hpos : (0 : ℤ) < (p : ℤ) - 1 := by have := hp.one_lt; omega
    nlinarith
  obtain ⟨adjoint_relation_of_local_coordinates, h_arg_1904, adj_101⟩ := hoff
  set AffineLieDomainMap := eventually_zero_of_wronskian_eq_zero.baseChange (AlgebraicClosure F) with h_loc_23711
  have hx : ∀ X : weierstrass_representation_space W, X ≠ 0 → (e.symm X).xRep 0 =
      (X.xRep 0 - algebraMap F _ r) / algebraMap F _ mem_subfield_of_algebraic_sequence := by
    intro X hX
    have h := he (e.symm X) (by simpa using hX)
    rw [e.apply_symm_apply] at h
    have hu : algebraMap F (AlgebraicClosure F) mem_subfield_of_algebraic_sequence ≠ 0 := by simpa using hu2
    rw [h]; field_simp; ring
  have hinv : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, (∀ y, v (σ y) = v y) →
      ∀ P, local_point_height v AffineLieDomainMap (e.symm (galois_action_on_points W σ P)) = local_point_height v AffineLieDomainMap (e.symm P) := by
    intro σ hσ P
    by_cases hP : P = 0
    · rw [hP, map_zero]
    have h_loc_19612 : galois_action_on_points W σ P ≠ 0 := by
      intro h
      apply hP
      cases P with
      | zero => rfl
      | some hP' => simp [galois_action_on_points, WeierstrassCurve.Affine.Point.map_some] at h
    have h_loc_17434 : (e.symm (galois_action_on_points W σ P)).xRep 0 = σ ((e.symm P).xRep 0) := by
      rw [hx _ h_loc_19612, hx _ hP, galois_action_x_rep, map_div₀, map_sub, σ.commutes, σ.commutes]
    unfold local_point_height
    rw [h_loc_17434, hσ]
  obtain ⟨lie_adjoint_matrix, J, h_le_3292, blo_104, hcomm⟩ := hN
  obtain ⟨n, s, k, h_loc_3528⟩ := exists_torsion_bound_parameters p hp h_le_7115
  obtain ⟨κ, hκ⟩ := h_arg_3568 n h_loc_3528.1
  obtain ⟨ρ, hρ⟩ := h_arg_8610 p (by omega)
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  let ι : AlgebraicClosure F →+* ℂ := (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure F)).toRingHom
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have hrel := congrArg (fun x => ι (algebraMap F (AlgebraicClosure F) x)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
    rw [h, sub_self, mul_eq_zero] at hrel
    rcases hrel with h' | h'
    · norm_num at h'
    · exact hΔ (by simpa using h')
  obtain ⟨τ, μ, -, orbit_height, -⟩ := hMod _ _ hc
  obtain ⟨eg, pair_eq_code_of_equality, ζ, hbg, -, hζ, hact⟩ := h_loc_22745 F W p n s k κ ρ ι τ μ hΔ (by omega) h_loc_3528 hκ hρ orbit_height
  have h_loc_16132 : ζ ^ p = 1 := by
    apply ι.injective
    rw [map_pow, hζ, ← AddChar.map_nsmul_eq_pow, map_one ι]
    simp
  have : NeZero p := ⟨hp.ne_zero⟩
  have hζ1 : ζ ≠ 1 := by
    intro h
    have h' := hζ
    rw [h, map_one, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at h'
    exact one_ne_zero (ZMod.injective_stdAddChar h').symm
  have hpm1 : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, (∀ y, v (σ y) = v y) →
      σ ζ = ζ ∨ σ ζ * ζ = 1 := by
    intro σ hσ
    obtain ⟨t, g, h_loc_11317, hg, -⟩ := hact σ
    obtain ⟨f, hf⟩ := exists_common_number_field lie_adjoint_matrix h_le_3292.1 h_le_3292.2 lie_adjoint_matrix (galois_action_on_points W σ)
    obtain ⟨h, hh⟩ := exists_common_number_field eg hbg.1 hbg.2 lie_adjoint_matrix (AddMonoidHom.id _)
    have h_inj_135 : Function.Injective h := fun a b hab => h_le_3292.1 (by
      have h1 := hh a; have h2 := hh b; simp only [AddMonoidHom.id_apply] at h1 h2
      rw [← h1, ← h2, hab])
    obtain ⟨δ, hδ, h_loc_6396⟩ := exists_plucker_multiplier h h_inj_135
    have hhf : ∀ a, h (f a) = ![h a 0, t * h a 1] ᵥ* g.1 := by
      intro a
      apply hbg.1
      have h1 := hh (f a); have h2 := hh a; simp only [AddMonoidHom.id_apply] at h1 h2
      rw [h1, hf, ← h2, hg]
    have ht : ∀ a b, plucker_coordinates (f a) (f b) = t * plucker_coordinates a b := by
      intro a b
      have h1 := h_loc_6396 (f a) (f b)
      rw [hhf, hhf, plucker_scaled_vec_mul, h_loc_6396 a b, Matrix.SpecialLinearGroup.det_coe, mul_one] at h1
      apply mul_left_cancel₀ hδ
      linear_combination -h1
    obtain ⟨sg, hsg⟩ := hcomm σ
    have h_ne_zero_517 : ∀ a, f (a ᵥ* J) = (sg : ℤ) • (f a ᵥ* J) := by
      intro a
      apply h_le_3292.1
      rw [hf, map_zsmul]
      exact hsg a (f a) (hf a).symm
    let S : AddSubgroup (Fin 2 → ZMod p) :=
      { carrier := {a | local_point_height v AffineLieDomainMap (e.symm (lie_adjoint_matrix a)) = 1}
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq, map_add] at *
          rw [local_height_add_eq v AffineLieDomainMap hL wed_100 ind_103 _ _ hb, ha]
        zero_mem' := by simp [local_height_zero_1 v AffineLieDomainMap ind_103]
        neg_mem' := fun {a} ha => by
          simp only [Set.mem_ofPred_eq, map_neg] at *
          rw [local_point_height_neg v AffineLieDomainMap hL wed_100 ind_103, ha] }
    have h_mem_2308 : ∀ a, a ∈ S ↔ local_point_height v AffineLieDomainMap (e.symm (lie_adjoint_matrix a)) = 1 := fun a => Iff.rfl
    have hS : S ≠ ⊤ := by
      obtain ⟨a, ha⟩ := h_le_3292.2 (e adjoint_relation_of_local_coordinates) (by rw [← map_nsmul, h_arg_1904, map_zero])
      intro htop
      have : a ∈ S := htop ▸ AddSubgroup.mem_top a
      rw [h_mem_2308, ha, e.symm_apply_apply] at this
      exact adj_101 this
    have bracket_cartan_lowering : ∀ a ∈ S, f a ∈ S := by
      intro a ha
      rw [h_mem_2308] at ha ⊢
      rw [hf, hinv σ hσ, ha]
    have projection_intertwines_matrix : ∀ a, f a - a ∈ S ∨ f a + a ∈ S := by
      intro a
      have heq : local_point_height v AffineLieDomainMap (e.symm (lie_adjoint_matrix (f a))) = local_point_height v AffineLieDomainMap (e.symm (lie_adjoint_matrix a)) := by
        rw [hf, hinv σ hσ]
      rcases local_height_add_or_sub_eq_one v AffineLieDomainMap hL wed_100 ind_103 _ _ heq with h1 | h1
      · right; rw [h_mem_2308, map_add, map_add]; exact h1
      · left; rw [h_mem_2308, map_sub, map_sub]; exact h1
    rcases subgroup_action_of_intertwining blo_104 f sg h_ne_zero_517 S hS bracket_cartan_lowering projection_intertwines_matrix t ht with rfl | rfl
    · left; rw [h_loc_11317, ZMod.val_one, pow_one]
    · right
      rw [h_loc_11317, ← pow_succ]
      have hdvd : p ∣ (-1 : ZMod p).val + 1 := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast [ZMod.natCast_val, ZMod.cast_id', id]
        ring
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, pow_mul, h_loc_16132, one_pow]
  have h1 := h_loc_2301 ζ h_loc_16132 hζ1 hpm1
  have h2 := WeierstrassReduction_2.finite_place_order_prime_le w p hp
  omega

end Corollaries_1
