module
public import P.JacobianSystem_M69832
public import P.WeierstrassHeightEstimate_M61718
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open w_arith.V.EffectiveForm_1

theorem matrix_size_le_square_1 (g : ℕ) : matrix_size_bound_3 g ≤ (g + 2) ^ 2 := by
  unfold matrix_size_bound_3
  have h := Nat.div_le_self (g * (g + 1)) 2
  nlinarith

theorem matrix_size_le_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (g M : ℕ) : matrix_size_bound_3 g ≤ G (g + M) := by
  refine (matrix_size_le_square_1 g).trans ((Nat.pow_le_pow_left (by omega : g + 2 ≤ g + M + 2) 2).trans ?_)
  exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)

theorem jacobian_bound_mono {𝒞 : Cone} {s s' : ℕ} (hs : s ≤ s') (h : 𝒞.jacobian_level_condition s) : 𝒞.jacobian_level_condition s' := by
  obtain ⟨exists_finite_bihomogeneous_relations, q, hI, hc, h_mem_1227, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, h_mem_1469⟩ := h
  have hz : ((s : ℤ)) ≤ s' := by exact_mod_cast hs
  refine ⟨exists_finite_bihomogeneous_relations, q, hI, hc.trans hs, fun G hG => ⟨(h_mem_1227 G hG).1.trans hs, fun a => ((h_mem_1227 G hG).2 a).trans hz⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hs, fun k => ⟨((hq y).2.2.2 k).1.trans hs,
      fun a => (((hq y).2.2.2 k).2 a).trans hz⟩⟩, hθ.trans hs, hη.trans hs, hΦ.trans hs, hA.trans hs,
    fun y => (hwt y).trans hs, hk.trans hs, fun f => ⟨(hW f).1.trans hs, fun a => ((hW f).2 a).trans hz⟩,
    fun α => ⟨(hΔ α).1.trans hs, fun a => ((hΔ α).2 a).trans hz⟩,
    fun α i => ⟨(h_mem_1469 α i).1.trans hs, fun a => ((h_mem_1469 α i).2 a).trans hz⟩⟩

theorem polynomial_degree_condition_63 : polynomial_product_bound_of_jacobian_system := by
  intro h_loc_6955 M₁ M₂ G G' hGG' hL hR h_loc_24996 hpres hcone h_loc_2874 g hg
  have h_loc_21843 : Num_100 G := hGG'.1
  refine ⟨Nat.mul_pos (hL g hg).1 (hR g).1, fun M hM hdvd => ?_⟩
  have h_loc_9611 : polynomial_level_condition g M := (hL g hg).2 M hM ((Dvd.intro _ rfl).trans hdvd)
  have hrel : bombieri_lang_height_condition g M (G (g + M)) := (hR g).2 M hM ((Dvd.intro_left _ rfl).trans hdvd)
  have h0 : g + M ≤ G (g + M) := (Num_100.weight_lt_of_boundary_bound h_loc_21843 _).le
  have h_loc_17504 := h_loc_24996 g M (G (g + M)) h_loc_9611 h0 hrel
  obtain ⟨P, hP⟩ := hpres g M (G (G (g + M))) h_loc_9611 (h0.trans (Num_100.weight_lt_of_boundary_bound h_loc_21843 _).le) h_loc_17504
  obtain ⟨T, hT⟩ := hcone g M _ P h_loc_9611 hP
  obtain ⟨b, hb, hS⟩ := h_loc_2874 g M _ T h_loc_9611 hT
  obtain ⟨𝒞, hθ, hsize, hS'⟩ := h_loc_6955 g M _ T _ b (G^[5] (g + M)) hT (Num_100.weight_lt_of_boundary_bound h_loc_21843 _).le hS
  have h_loc_11645 : 𝒞.jacobian_level_condition (2 ^ (G^[4] (g + M) + matrix_size_bound_3 g)) := hsize
  have hB : ∀ {i x : ℕ}, x ≤ G^[i] (g + M) → i ≤ 99 → x ≤ G' (g + M) := fun hx hi => hGG'.le hx hi
  have hf : matrix_size_bound_3 g ≤ G^[4] (g + M) := h_loc_21843.up (i := 1) (matrix_size_le_prime_power_window h_loc_21843 g M) (by norm_num)
  have hsum : G^[4] (g + M) + matrix_size_bound_3 g ≤ G^[5] (g + M) := h_loc_21843.lev_100 le_rfl hf
  have ten_101 : 2 ^ (G^[4] (g + M) + matrix_size_bound_3 g) ≤ G^[6] (g + M) := h_loc_21843.two_pow_succ_le_of_scale_separation hsum
  have hsq : 2 ^ (G^[4] (g + M) + matrix_size_bound_3 g) * 2 ^ (G^[4] (g + M) + matrix_size_bound_3 g) ≤ G^[7] (g + M) :=
    h_loc_21843.mat_101 ten_101 ten_101
  have hb' : b ≤ G' (g + M) := hB (i := 5) hb (by norm_num)
  have hp : G^[5] (g + M) ≤ G' (g + M) := hB le_rfl (by norm_num)
  have hc := hB hsq (by norm_num)
  refine ⟨𝒞, hθ, jacobian_bound_mono (hB ten_101 (by norm_num)) h_loc_11645, ?_⟩
  refine w_arith.AbelianHeights_1.ExplicitInequalities_1.degree_growth_mono (fun _ => ?_) (w_arith.AbelianHeights_1.ExplicitInequalities_1.weierstrass_height_bound_spec 𝒞 g _ b (G' (g + M)) _ _
    hS' (w_arith.AbelianHeights_1.ExplicitInequalities_1.jacobian_level_square h_loc_11645) hb' (.inr (.inr (w_arith.AbelianHeights_1.ExplicitInequalities_1.lt_mul_matrix_size_sub_two (by omega)))))
  unfold w_arith.AbelianHeights_1.ExplicitInequalities_1.weierstrass_height_bound
  omega

end w_arith.AbelianHeights_1.PolynomialRelations_11
