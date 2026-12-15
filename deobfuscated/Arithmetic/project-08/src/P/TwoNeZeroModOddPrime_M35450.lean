module
public import P.IsotropicVectorsModOddPrime_M54281

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 Matrix
open scoped MatrixGroups

namespace prime_residue_field_condition

variable {p : ℕ} [Fact p.Prime]

private def field_cardinality_bound (m : ℕ) : ℕ := 2 ^ m

private theorem exponential_lt_finset_bound (n m : ℕ) (hn : n ≠ 0) (hm : 8 * n ≤ m) : (144 + 1) ^ n < field_cardinality_bound m := by
  have h1 : (144 + 1) ^ n < (2 ^ 8) ^ n := Nat.pow_lt_pow_left (by norm_num) hn
  rw [← pow_mul] at h1
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hm)

private theorem finset_bound_lower_estimates (m : ℕ) (hm : 2 ^ 147 ≤ m) :
    2 < field_cardinality_bound m ∧ 10 ^ 4 ≤ field_cardinality_bound m ∧ (144 + 1) ^ 2 ^ 144 < field_cardinality_bound m := by
  have h_le_3817 : 14 ≤ m := le_trans (by norm_num) hm
  have hei_109 : 2 ^ 14 ≤ field_cardinality_bound m := Nat.pow_le_pow_right (by norm_num) h_le_3817
  refine ⟨lt_of_lt_of_le (by norm_num) hei_109, le_trans (by norm_num) hei_109, ?_⟩
  exact exponential_lt_finset_bound (2 ^ 144) m (pow_pos (by norm_num) _).ne' (le_trans (by norm_num) hm)

omit [Fact p.Prime] in
theorem large_prime_bounds (hp : weierstrass_degree_bound_1 ≤ p) :
    p ≠ 2 ∧ 10 ^ 4 ≤ p ∧ (144 + 1) ^ 2 ^ 144 < p := by
  have hT : weierstrass_degree_bound_1 = field_cardinality_bound (2 ^ 160) := rfl
  rw [hT] at hp
  obtain ⟨h2, h4, hR⟩ := finset_bound_lower_estimates (2 ^ 160) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  exact ⟨(lt_of_lt_of_le h2 hp).ne', h4.trans hp, lt_of_lt_of_le hR hp⟩

theorem two_ne_zero_mod_odd_prime (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  have hle := Nat.le_of_dvd (by norm_num) h'
  have has_independent_restrictions := (Fact.out : p.Prime).two_le
  omega

theorem affine_plane_norm_sq_expansion (x₀ u w : Fin 3 → ZMod p) (s t : ZMod p) :
    (x₀ + s • u + t • w) ⬝ᵥ (x₀ + s • u + t • w) =
      x₀ ⬝ᵥ x₀ + 2 * s * (x₀ ⬝ᵥ u) + 2 * t * (x₀ ⬝ᵥ w) + s ^ 2 * (u ⬝ᵥ u)
        + 2 * s * t * (u ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ w) := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm u x₀, dotProduct_comm w x₀, dotProduct_comm w u]
  ring

theorem affine_plane_dot_expansion (x₀ u w v : Fin 3 → ZMod p) (s t : ZMod p) :
    (x₀ + s • u + t • w) ⬝ᵥ v = x₀ ⬝ᵥ v + s * (u ⬝ᵥ v) + t * (w ⬝ᵥ v) := by
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]

theorem exists_nonzero_avoiding_dot_products (hp : 10 ^ 4 ≤ p) (Z : Finset (Fin 3 → ZMod p)) (int_109 : Z.card ≤ 200)
    (u : Fin 3 → ZMod p) : ∃ B : ZMod p, B ≠ 0 ∧ ∀ z ∈ Z, z ⬝ᵥ u ≠ B := by
  obtain ⟨B, hB⟩ : ∃ B : ZMod p, B ∉ insert 0 (Z.image fun z => z ⬝ᵥ u) := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset (ZMod p)) ⊆ insert 0 (Z.image fun z => z ⬝ᵥ u) :=
      fun B _ => h B
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_univ, ZMod.card] at hcard
    have h_mem_1598 := (Finset.card_insert_le (0 : ZMod p) (Z.image fun z => z ⬝ᵥ u)).trans
      (Nat.succ_le_succ (Finset.card_image_le.trans int_109))
    omega
  rw [Finset.mem_insert, Finset.mem_image, not_or] at hB
  refine ⟨B, hB.1, fun z hz h_loc_14058 => hB.2 ⟨z, hz, h_loc_14058⟩⟩

theorem exists_dot_product_eq (u : Fin 3 → ZMod p) (hu : u ≠ 0) (B : ZMod p) :
    ∃ x₀ : Fin 3 → ZMod p, x₀ ⬝ᵥ u = B := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  refine ⟨(B / u i) • Pi.single i 1, ?_⟩
  rw [smul_dotProduct, single_one_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hi]

def residue_phase_1 (B : ZMod p) (u : Fin 3 → ZMod p) (i : SL(2, ZMod p) × (Fin 3 → ZMod p)) :
    ZMod p :=
  2 * B * (i.1 0 0 / i.1 1 0) - 2 * (i.1 1 0)⁻¹ * (u ⬝ᵥ i.2)

def residue_pairing_3 (w : Fin 3 → ZMod p) (i : SL(2, ZMod p) × (Fin 3 → ZMod p)) : ZMod p :=
  i.1 0 0 / i.1 1 0 * (w ⬝ᵥ w)

def translated_residue_pairing (x₀ w : Fin 3 → ZMod p) (i : SL(2, ZMod p) × (Fin 3 → ZMod p)) : ZMod p :=
  2 * (i.1 0 0 / i.1 1 0) * (x₀ ⬝ᵥ w) - 2 * (i.1 1 0)⁻¹ * (w ⬝ᵥ i.2)

def transformed_triple_residue (x₀ : Fin 3 → ZMod p) (i : SL(2, ZMod p) × (Fin 3 → ZMod p)) : ZMod p :=
  i.1 0 0 / i.1 1 0 * (x₀ ⬝ᵥ x₀) - 2 * (i.1 1 0)⁻¹ * (x₀ ⬝ᵥ i.2)

theorem affine_plane_phase_expansion (g : SL(2, ZMod p)) (x₀ u w v : Fin 3 → ZMod p) (B s t : ZMod p)
    (h_ne_zero_489 : u ⬝ᵥ u = 0) (huw : u ⬝ᵥ w = 0) (hB : x₀ ⬝ᵥ u = B) :
    (g 0 0 * ((x₀ + s • u + t • w) ⬝ᵥ (x₀ + s • u + t • w))
        - 2 * ((x₀ + s • u + t • w) ⬝ᵥ v)) / g 1 0 =
      transformed_triple_residue x₀ (g, v) + (residue_phase_1 B u (g, v) * s + residue_pairing_3 w (g, v) * t ^ 2
        + translated_residue_pairing x₀ w (g, v) * t) := by
  rw [affine_plane_norm_sq_expansion, affine_plane_dot_expansion, h_ne_zero_489, huw, hB]
  simp only [transformed_triple_residue, residue_phase_1, residue_pairing_3, translated_residue_pairing]
  ring

theorem nontriangular_fiber_estimate (h_loc_22129 : prime_character_condition) (hp2 : p ≠ 2)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (trace_bound_of_entry_bounds : J.trace = 0) (dif_105 : J.det ≠ 0) (blo_104 : J 1 0 ≠ 0)
    (s : Finset SL(2, ZMod p)) (hs : s ⊆ special_linear_fiber J) (h_le_5896 : ∀ g ∈ s, g 1 0 ≠ 0)
    (V : Finset (Fin 3 → ZMod p)) (hV : V.card ≤ 36) (B : ZMod p) (hB : B ≠ 0)
    (u : Fin 3 → ZMod p) (z : ZMod p) :
    ((s ×ˢ V).filter fun i => residue_phase_1 B u i = z).card ≤ 144 := by
  have hper : ∀ v ∈ V, (s.filter fun g => residue_phase_1 B u (g, v) = z).card ≤ 4 := by
    intro v _
    refine le_trans (Finset.card_le_card ?_)
      (h_loc_22129 p hp2 J trace_bound_of_entry_bounds dif_105 blo_104 (2 * B) (-(2 * (u ⬝ᵥ v))) z
        (Or.inl (mul_ne_zero (two_ne_zero_mod_odd_prime hp2) hB)))
    intro g hg
    rw [Finset.mem_filter] at hg ⊢
    refine ⟨hs hg.1, ?_⟩
    have hlo_156 := h_le_5896 g hg.1
    rw [← hg.2]
    simp only [residue_phase_1]
    field_simp
    ring
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  calc ∑ v ∈ V, ∑ g ∈ s, (if residue_phase_1 B u (g, v) = z then 1 else 0)
      ≤ ∑ _v ∈ V, 4 := by
        refine Finset.sum_le_sum fun v wed_100 => ?_
        rw [← Finset.card_filter]
        exact hper v wed_100
    _ ≤ 144 := by
        rw [Finset.sum_const, smul_eq_mul]
        omega

theorem antipodal_free_fiber_estimate (h_arg_14003 : residue_action_condition) (hp2 : p ≠ 2)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (trace_bound_of_entry_bounds : J.trace = 0) (dif_105 : J.det ≠ 0)
    (s : Finset SL(2, ZMod p)) (hs : s ⊆ special_linear_fiber J)
    (hsg : ∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s) (V : Finset (Fin 3 → ZMod p)) (ν : ZMod p) (hν : ν ≠ 0)
    (hV : ∀ v ∈ V, v ⬝ᵥ v = ν) (x₀ u w : Fin 3 → ZMod p) (B : ZMod p) (hww : w ⬝ᵥ w ≠ 0)
    (h_loc_2977 : ∀ y : Fin 3 → ZMod p, y ⬝ᵥ u = 0 → y ⬝ᵥ w = 0 → ∃ l : ZMod p, y = l • u)
    (hlo_136 : ∀ v ∈ V, ∀ v' ∈ V, ∀ a b : ZMod p, u ≠ a • v + b • v') :
    ∀ i ∈ s ×ˢ V, ∀ j ∈ s ×ˢ V, residue_phase_1 B u i = residue_phase_1 B u j →
      residue_pairing_3 w i = residue_pairing_3 w j → translated_residue_pairing x₀ w i = translated_residue_pairing x₀ w j → i = j := by
  rintro ⟨g, v⟩ hi ⟨g', v'⟩ hj hf ha hb
  rw [Finset.mem_product] at hi hj
  simp only [residue_phase_1, residue_pairing_3, translated_residue_pairing] at hf ha hb
  have h2 := two_ne_zero_mod_odd_prime hp2
  have hα : g 0 0 / g 1 0 = g' 0 0 / g' 1 0 := mul_right_cancel₀ hww ha
  rw [hα] at hf hb
  have hfu : (g 1 0)⁻¹ * (u ⬝ᵥ v) = (g' 1 0)⁻¹ * (u ⬝ᵥ v') := by
    have : 2 * ((g 1 0)⁻¹ * (u ⬝ᵥ v)) = 2 * ((g' 1 0)⁻¹ * (u ⬝ᵥ v')) := by
      linear_combination -hf
    exact mul_left_cancel₀ h2 this
  have hbw : (g 1 0)⁻¹ * (w ⬝ᵥ v) = (g' 1 0)⁻¹ * (w ⬝ᵥ v') := by
    have : 2 * ((g 1 0)⁻¹ * (w ⬝ᵥ v)) = 2 * ((g' 1 0)⁻¹ * (w ⬝ᵥ v')) := by
      linear_combination -hb
    exact mul_left_cancel₀ h2 this
  obtain ⟨l, hl⟩ := h_loc_2977 ((g 1 0)⁻¹ • v - (g' 1 0)⁻¹ • v')
    (by rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        dotProduct_comm v, dotProduct_comm v', hfu, sub_self])
    (by rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        dotProduct_comm v, dotProduct_comm v', hbw, sub_self])
  have h_loc_23247 : (g 1 0)⁻¹ • v = (g' 1 0)⁻¹ • v' := by
    by_cases hlo_200 : l = 0
    · rw [hlo_200, zero_smul, sub_eq_zero] at hl
      exact hl
    · exfalso
      refine hlo_136 v hi.2 v' hj.2 (l⁻¹ * (g 1 0)⁻¹) (-(l⁻¹ * (g' 1 0)⁻¹)) ?_
      funext k
      have hk := congrFun hl k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hk ⊢
      field_simp
      linear_combination -hk
  have h_ne_zero_247 : v ⬝ᵥ v ≠ 0 := by rw [hV v hi.2]; exact hν
  have h_loc_11850 : v' ⬝ᵥ v' = v ⬝ᵥ v := by rw [hV v hi.2, hV v' hj.2]
  rcases h_arg_14003 p hp2 J trace_bound_of_entry_bounds dif_105 g (hs hi.1) g' (hs hj.1) v v' h_ne_zero_247 h_loc_11850 (hsg g hi.1).1
      (hsg g' hj.1).1 hα h_loc_23247 with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
  · rfl
  · exact absurd hj.1 (hsg g hi.1).2

theorem add_char_ne_zero {K : Type} [Field K] (ψ : AddChar (ZMod p) K) (a : ZMod p) : ψ a ≠ 0 := by
  intro h
  have h' := ψ.map_add_eq_mul a (-a)
  rw [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at h'
  exact one_ne_zero h'

end prime_residue_field_condition

open prime_residue_field_condition in
theorem residue_field_property : prime_residue_field_condition := by
  intro h_loc_22129 h_loc_19247 h_arg_14003 h_arg_4934 p _ K _ ψ J s V Z ν c hψ hp trace_bound_of_entry_bounds dif_105 blo_104 hs hsne hsg h_ne_zero_681
    h_loc_15206 hν hV int_109 hc
  obtain ⟨hp2, h_le_3848, h_loc_18163⟩ := large_prime_bounds hp
  obtain ⟨u, w, hu0, h_ne_zero_489, huw, hww, h_loc_2977, hlo_136⟩ := h_loc_19247 p h_le_3848 V h_loc_15206
  obtain ⟨B, hB0, h_mem_481⟩ := exists_nonzero_avoiding_dot_products h_le_3848 Z int_109 u
  obtain ⟨x₀, hx₀⟩ := exists_dot_product_eq u hu0 B
  by_contra hcon
  push Not at hcon
  have house_zero_2 := h_arg_4934 p K ψ (SL(2, ZMod p) × (Fin 3 → ZMod p)) (s ×ˢ V) (residue_phase_1 B u)
    (residue_pairing_3 w) (translated_residue_pairing x₀ w) (fun i => c i.1 i.2 * ψ (transformed_triple_residue x₀ i)) 144 hψ h_loc_18163
    (antipodal_free_fiber_estimate h_arg_14003 hp2 J trace_bound_of_entry_bounds dif_105 s hs hsg V ν hν hV x₀ u w B hww h_loc_2977 hlo_136)
    (nontriangular_fiber_estimate h_loc_22129 hp2 J trace_bound_of_entry_bounds dif_105 blo_104 s hs (fun g hg => (hsg g hg).1) V h_loc_15206 B hB0 u)
    (by
      intro σ τ
      have hx : x₀ + σ • u + τ • w ∉ Z := by
        intro h_loc_21712
        refine h_mem_481 _ h_loc_21712 ?_
        rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, hx₀,
          dotProduct_comm w u, h_ne_zero_489, huw, smul_zero, smul_zero, add_zero, add_zero]
      rw [← hcon _ hx, Finset.sum_product]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun v _ => ?_
      rw [affine_plane_phase_expansion g x₀ u w v B σ τ h_ne_zero_489 huw hx₀, ψ.map_add_eq_mul (transformed_triple_residue x₀ (g, v))]
      dsimp only
      ring)
  obtain ⟨g, hg⟩ := hsne
  obtain ⟨v, wed_100⟩ := h_ne_zero_681
  have h0 := house_zero_2 (g, v) (Finset.mem_product.mpr ⟨hg, wed_100⟩)
  exact mul_ne_zero (hc g hg v wed_100) (add_char_ne_zero ψ _) h0

end w_arith.Variants_1.is_surjective_mod_prime
