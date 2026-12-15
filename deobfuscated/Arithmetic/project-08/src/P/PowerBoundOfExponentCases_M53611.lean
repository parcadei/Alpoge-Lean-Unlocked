module
public import P.ConjugateEntryNormBound_M69478

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open AbcStatement_1 Corollaries_1 NumberField UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

namespace global_torsion_of_local_curve_data

variable {p : ℕ} [Fact p.Prime]

theorem norm_sum_le_card_mul {α : Type} (t : Finset α) (f : α → ℂ) (M : ℝ)
    (h : ∀ a ∈ t, ‖f a‖ ≤ M) : ‖∑ a ∈ t, f a‖ ≤ t.card * M := by
  calc ‖∑ a ∈ t, f a‖ ≤ ∑ _a ∈ t, M := norm_sum_le_of_le t h
    _ = t.card * M := by rw [Finset.sum_const, nsmul_eq_mul]

theorem card_residue_triples : Fintype.card (Fin 3 → ZMod p) = p ^ 3 := by
  simp [ZMod.card]

theorem special_linear_fiber_card_le (J : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ((special_linear_fiber J).card : ℝ) ≤ (p : ℝ) ^ 4 := by
  have h1 : (special_linear_fiber J).card ≤ Fintype.card (Fin 2 → Fin 2 → ZMod p) :=
    (Finset.card_filter_le _ _).trans (by
      rw [Finset.card_univ]
      exact Fintype.card_le_of_injective (fun g : SL(2, ZMod p) => (g.1 : Fin 2 → Fin 2 → ZMod p))
        Subtype.val_injective)
  have h2 : Fintype.card (Fin 2 → Fin 2 → ZMod p) = p ^ 4 := by
    simp [ZMod.card, ← pow_mul]
  exact_mod_cast h1.trans h2.le

theorem tensor_action_norm_le (h_loc_4403 : conjugate_entry_norm_bound) {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}
    (hw : representation_condition ρ) (g : SL(2, ZMod p)) {φ : (Fin 3 → ZMod p) → ℂ} {M : ℝ} (hφ : ∀ y, ‖φ y‖ ≤ M)
    (x : Fin 3 → ZMod p) : ‖tensor_action_1 ρ g φ x‖ ≤ (p : ℝ) ^ 3 * M := by
  have h := norm_sum_le_card_mul Finset.univ (fun y => (∏ i, ρ g (x i) (y i)) * φ y) M
    (fun y _ => by
      rw [norm_mul, norm_prod]
      calc (∏ i, ‖ρ g (x i) (y i)‖) * ‖φ y‖ ≤ 1 * M :=
            mul_le_mul (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
              simpa using h_loc_4403 p ρ hw (RingEquiv.refl ℂ) g (x i) (y i)) (hφ y) (norm_nonneg _)
              zero_le_one
        _ = M := one_mul M)
  rwa [Finset.card_univ, card_residue_triples, Nat.cast_pow] at h

theorem conjugate_representation_estimate (h_le_1485 : weierstrass_character_condition_1) (hC : modular_form_conjugation_condition) (h_arg_3889 : theta_coefficient_formula) {n s k : ℕ}
    {κ : (Fin 3 → ℤ) → ℤ} {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hp : 20 ≤ p)
    (ht : torsion_bound_condition_1 p n s k) (hs : modular_weight_condition_1 n κ) (hw : representation_condition ρ) (σ : ℂ ≃+* ℂ) {c₄ c₆ μ μ' : ℂ}
    {τ τ' : ℍ} (orbit_height : vojta_estimate_condition c₄ c₆ τ μ) (h_loc_19431 : vojta_estimate_condition (σ c₄) (σ c₆) τ' μ') :
    ∃ γ : SL(2, ℤ), ∀ y, σ (μ ^ k * torsion_coordinate_value κ s τ y) =
      μ' ^ k * tensor_action_1 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (torsion_coordinate_value κ s τ') y := by
  have hF := fun x => h_arg_3889 p n s k κ ρ hp ht hs hw x
  choose g hg hint _ _ using hF
  have h_loc_2143 : ∀ x, (g x : ℍ → ℂ) = fun τ => torsion_coordinate_value κ s τ x := fun x => funext (hg x)
  have h_loc_11455 := (h_le_1485 p n s k κ ρ hp ht hs hw).1
  have h_loc_6759 : ∀ (γ : SL(2, ℤ)) x, (g x : ℍ → ℂ) ∣[(k : ℤ)] γ =
      ∑ y, (∏ i, ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (x i) (y i)) • (g y : ℍ → ℂ) := by
    intro γ x
    funext τ
    rw [h_loc_2143, h_loc_11455 γ τ x]
    simp [tensor_action_1, Finset.sum_apply, hg]
  obtain ⟨γ, hγ⟩ := hC p (Fin 3 → ZMod p) (fun _ => k) g σ (Equiv.refl _) (by omega) (fun _ => rfl)
    (fun x γ => by
      rw [h_loc_6759 γ x]
      exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl, rfl⟩))
    (fun x m => by obtain ⟨a, ha⟩ := hint x m; simp [ha])
    c₄ c₆ τ τ' μ μ' orbit_height h_loc_19431
  refine ⟨γ, fun y => ?_⟩
  have h := hγ y
  simp only [Equiv.refl_apply] at h
  rw [← hg y, h, h_loc_2143, h_loc_11455 γ τ' y]

theorem conjugate_modular_value_bound (h_loc_4403 : conjugate_entry_norm_bound) {s k : ℕ} {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hw : representation_condition ρ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (σ : ℂ ≃+* ℂ) {μ μ' : ℂ} {τ τ' : ℍ} (γ : SL(2, ZMod p)) {M : ℝ}
    (hM : ∀ y : Fin 3 → ZMod p, ‖torsion_coordinate_value κ s τ' y‖ ≤ M)
    (hconj : ∀ y : Fin 3 → ZMod p, σ (μ ^ k * torsion_coordinate_value κ s τ y) = μ' ^ k * tensor_action_1 ρ γ (torsion_coordinate_value κ s τ') y)
    (x : Fin 3 → ZMod p) :
    ‖σ (μ ^ k * representation_transform ρ J (torsion_coordinate_value κ s τ) x)‖ ≤
      (p : ℝ) ^ 4 * ((p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))) := by
  have first_period_eq : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hsum : μ ^ k * representation_transform ρ J (torsion_coordinate_value κ s τ) x =
      ∑ h ∈ special_linear_fiber J, ∑ y, (∏ i, ρ h (x i) (y i)) * (μ ^ k * torsion_coordinate_value κ s τ y) := by
    simp only [representation_transform, tensor_action_1, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun y _ => by ring
  have inner : ∀ h : SL(2, ZMod p),
      ‖σ (∑ y, (∏ i, ρ h (x i) (y i)) * (μ ^ k * torsion_coordinate_value κ s τ y))‖ ≤
        (p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M)) := by
    intro h
    rw [map_sum]
    have hb := norm_sum_le_card_mul Finset.univ
      (fun y => σ ((∏ i, ρ h (x i) (y i)) * (μ ^ k * torsion_coordinate_value κ s τ y))) (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))
      (fun y _ => by
        rw [map_mul, hconj, norm_mul, norm_mul, norm_pow, map_prod, norm_prod]
        calc (∏ i, ‖σ (ρ h (x i) (y i))‖) * (‖μ'‖ ^ k * ‖tensor_action_1 ρ γ (torsion_coordinate_value κ s τ') y‖)
            ≤ 1 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M)) :=
              mul_le_mul (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ =>
                  h_loc_4403 p ρ hw σ h (x i) (y i))
                (mul_le_mul_of_nonneg_left (tensor_action_norm_le h_loc_4403 hw γ hM y) (by positivity))
                (by positivity) zero_le_one
          _ = ‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M) := one_mul _)
    rwa [Finset.card_univ, card_residue_triples, Nat.cast_pow] at hb
  rw [hsum, map_sum]
  calc _ ≤ ((special_linear_fiber J).card : ℝ) * ((p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))) :=
        norm_sum_le_card_mul _ _ _ fun h _ => inner h
    _ ≤ _ := by gcongr; exact special_linear_fiber_card_le J

theorem discriminant_eq_scaled_modular_discriminant_1 {d c₄ c₆ μ : ℂ} {τ : ℍ} (hd : 1728 * d = c₄ ^ 3 - c₆ ^ 2)
    (h : vojta_estimate_condition c₄ c₆ τ μ) : d = μ ^ 12 * ModularForm.discriminant τ := by
  obtain ⟨-, h4, abv_100⟩ := h
  rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  subst h4 abv_100
  linear_combination hd / 1728

theorem modular_discriminant_norm_bound (hDL : discriminant_eisenstein_max_lower_bound) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) :
    1 / ‖ModularForm.discriminant τ‖ ≤
      1000 * max 1 ‖ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ‖ := by
  have hΔ : ModularForm.discriminant τ ≠ 0 := pow_ne_zero _ (ModularForm.eta_ne_zero τ.im_pos)
  have hpos : 0 < ‖ModularForm.discriminant τ‖ := norm_pos_iff.2 hΔ
  rw [norm_div, norm_pow]
  rcases le_max_iff.1 (hDL τ hτ) with h | h
  · calc 1 / ‖ModularForm.discriminant τ‖ ≤ 1000 := by rw [div_le_iff₀ hpos]; linarith
      _ ≤ _ := by nlinarith [le_max_left 1 (‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖)]
  · calc 1 / ‖ModularForm.discriminant τ‖ ≤
          1000 * (‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖) := by
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hpos]; linarith
      _ ≤ _ := by gcongr; exact le_max_right _ _

theorem power_bound_of_exponent_cases {k s : ℕ} (galois_compatibility_of_surjective_hom : s = 1 ∧ k = 2 ∨ s = 17 ∧ k = 10) {P Z m e D M : ℝ}
    (hP : 10 ^ 7 ≤ P) (h_diff : 0 ≤ Z)
    (int_109 : Z ≤ P ^ 4 * (P ^ 3 * (m ^ k * (P ^ 3 * (1000 * P ^ 2 * e ^ s))))) (hm : 0 < m) (he : 0 < e)
    (hD : D = e ^ 24) (hinv : 1 / D ≤ 1000 * M) (hM : 1 ≤ M) :
    Z ^ 24 / (m ^ 12 * D) ^ (2 * k) ≤ P ^ 300 * M ^ 3 := by
  subst hD
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP
  set A : ℝ := 1000 * P ^ 12 with hA
  have hZ' : Z ≤ A * (m ^ k * e ^ s) := by rw [hA]; convert int_109 using 1; ring
  have h_loc_12721 : Z ^ 24 / (m ^ 12 * e ^ 24) ^ (2 * k) ≤ A ^ 24 * (1 / e ^ 24) ^ 3 := by
    calc Z ^ 24 / (m ^ 12 * e ^ 24) ^ (2 * k)
        ≤ (A * (m ^ k * e ^ s)) ^ 24 / (m ^ 12 * e ^ 24) ^ (2 * k) := by
          gcongr
      _ = A ^ 24 * (1 / e ^ 24) ^ 3 := by
          have hm' : m ≠ 0 := hm.ne'
          have lie_bracket_eq_zero_of_ne : e ≠ 0 := he.ne'
          rcases galois_compatibility_of_surjective_hom with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> field_simp <;> ring
  have h_loc_2861 : 0 ≤ 1 / e ^ 24 := by positivity
  have h_loc_14487 : (1 / e ^ 24) ^ 3 ≤ (1000 * M) ^ 3 := pow_le_pow_left₀ h_loc_2861 hinv 3
  have h_loc_14626 : (10 : ℝ) ^ 84 ≤ P ^ 12 := by
    calc (10 : ℝ) ^ 84 = ((10 : ℝ) ^ 7) ^ 12 := by norm_num
      _ ≤ P ^ 12 := pow_le_pow_left₀ (by norm_num) hP 12
  have hconst : A ^ 24 * 1000 ^ 3 ≤ P ^ 300 := by
    rw [hA]
    have h_loc_13439 : (0 : ℝ) ≤ P ^ 288 := by positivity
    calc (1000 * P ^ 12) ^ 24 * 1000 ^ 3 = 10 ^ 81 * P ^ 288 := by ring
      _ ≤ P ^ 12 * P ^ 288 := by nlinarith
      _ = P ^ 300 := by ring
  calc Z ^ 24 / (m ^ 12 * e ^ 24) ^ (2 * k) ≤ A ^ 24 * (1 / e ^ 24) ^ 3 := h_loc_12721
    _ ≤ A ^ 24 * (1000 * M) ^ 3 := by gcongr
    _ = A ^ 24 * 1000 ^ 3 * M ^ 3 := by ring
    _ ≤ P ^ 300 * M ^ 3 := by gcongr

def field_cardinality_bound (m : ℕ) : ℕ := 2 ^ m

theorem number_field_parameter_lower_bound (m : ℕ) (hm : 24 ≤ m) : 10 ^ 7 ≤ field_cardinality_bound m :=
  (by norm_num : 10 ^ 7 ≤ 2 ^ 24).trans (Nat.pow_le_pow_right (by norm_num) hm)

theorem ten_million_le_of_degree_bound {q : ℕ} (hq : weierstrass_degree_bound_1 ≤ q) : 10 ^ 7 ≤ q :=
  (number_field_parameter_lower_bound (2 ^ 160) (by norm_num)).trans hq

end global_torsion_of_local_curve_data

open global_torsion_of_local_curve_data in
theorem weierstrass_reduction_4 : global_torsion_of_local_curve_data := by
  intro h_le_1485 hC h_le_5382 h_arg_3889 h_loc_108 h_loc_4403 h_arg_11095 hDL F _ _ W p n s k _ κ ρ J L _ _ _ z hΔ hp ht hs hw hz σ x
  obtain ⟨ι, τ, μ, orbit_height, h_arg_11364⟩ := hz
  obtain ⟨σ', hσ'⟩ := h_loc_108 L ι σ
  have h_le_1056 := ten_million_le_of_degree_bound hp
  have h_le_7115 : 20 ≤ p := le_trans (by norm_num) h_le_1056
  have hP : (10 : ℝ) ^ 7 ≤ p := by exact_mod_cast h_le_1056
  have hrel : 1728 * ι (algebraMap F L W.Δ) =
      ι (algebraMap F L W.c₄) ^ 3 - ι (algebraMap F L W.c₆) ^ 2 := by
    have h := congrArg (fun t => ι (algebraMap F L t)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at h
    exact h
  have h_loc_22248 : 1728 * σ' (ι (algebraMap F L W.Δ)) =
      σ' (ι (algebraMap F L W.c₄)) ^ 3 - σ' (ι (algebraMap F L W.c₆)) ^ 2 := by
    have h := congrArg σ' hrel
    simp only [map_mul, map_sub, map_pow, map_ofNat] at h
    exact h
  have has_matrix_derivative_at_ratio : σ' (ι (algebraMap F L W.Δ)) ≠ 0 := by
    rw [hσ']; exact (map_ne_zero σ).2 ((map_ne_zero _).2 hΔ)
  have h_loc_13305 : σ' (ι (algebraMap F L W.c₄)) ^ 3 ≠ σ' (ι (algebraMap F L W.c₆)) ^ 2 := by
    intro h
    apply has_matrix_derivative_at_ratio
    have h' := h_loc_22248
    rw [h, sub_self] at h'
    simpa using h'
  obtain ⟨τ', μ', hfd, h_loc_19431, -, -⟩ := h_le_5382 _ _ h_loc_13305
  obtain ⟨γ, hγ⟩ := conjugate_representation_estimate h_le_1485 hC h_arg_3889 h_le_7115 ht hs hw σ' orbit_height h_loc_19431
  have hκ : ∀ v, κ v ^ 2 ≤ 1 := fun v => by rw [hs.1 v]; split_ifs <;> norm_num
  have hθ : ∀ y : Fin 3 → ZMod p, ‖torsion_coordinate_value κ s τ' y‖ ≤ 1000 * (p : ℝ) ^ 2 * ‖ModularForm.eta τ'‖ ^ s := by
    intro y
    rw [torsion_coordinate_value, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right ((h_arg_11095 p κ τ' hκ hfd).2 y) (by positivity)
  have hnum := conjugate_modular_value_bound h_loc_4403 hw J σ' _ hθ hγ x
  have h_loc_10208 : σ (z x) = σ' (μ ^ k * representation_transform ρ J (torsion_coordinate_value κ s τ) x) := by rw [← hσ', h_arg_11364]
  have h_loc_6959 : σ (algebraMap F L W.Δ) = μ' ^ 12 * ModularForm.discriminant τ' := by
    rw [← hσ']; exact discriminant_eq_scaled_modular_discriminant_1 h_loc_22248 h_loc_19431
  have h_ne_zero_124 : σ (algebraMap F L (jInv_1 W)) =
      ModularForm.E₄ τ' ^ 3 / ModularForm.discriminant τ' := by
    have e1 : σ (algebraMap F L (jInv_1 W)) =
        σ' (ι (algebraMap F L W.c₄)) ^ 3 / σ (algebraMap F L W.Δ) := by
      simp only [jInv_1, map_div₀, map_pow, hσ']
    have hμ' := h_loc_19431.1
    rw [e1, h_loc_19431.2.1, h_loc_6959]
    field_simp
  have hm : 0 < ‖μ'‖ := norm_pos_iff.2 h_loc_19431.1
  have he : 0 < ‖ModularForm.eta τ'‖ := norm_pos_iff.2 (ModularForm.eta_ne_zero τ'.im_pos)
  have hD : ‖ModularForm.discriminant τ'‖ = ‖ModularForm.eta τ'‖ ^ 24 := by
    rw [ModularForm.discriminant, norm_pow]
  rw [map_div₀, map_pow, map_pow, norm_div, norm_pow, norm_pow, h_loc_10208, h_loc_6959, h_ne_zero_124, norm_mul, norm_pow]
  exact power_bound_of_exponent_cases (ht.2.2.imp (fun h => h.2) (fun h => h.2)) hP (norm_nonneg _) hnum hm he hD
    (modular_discriminant_norm_bound hDL hfd) (le_max_left _ _)

end w_arith.Variants_1.is_surjective_mod_prime
