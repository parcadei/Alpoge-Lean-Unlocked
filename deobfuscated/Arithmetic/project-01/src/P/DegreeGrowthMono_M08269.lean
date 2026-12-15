module
public import P.PolynomialFamilyHypothesis_M62118
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.ExplicitInequalities_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial valuation_level_condition

theorem cone_condition_iff_exists_bound (𝒞 : Cone) (g e b : ℕ) :
    𝒞.cone_degree_condition g e b ↔ ∃ p₁, 𝒞.exists_weighted_homogeneous_reduction_data g e b p₁ :=
  ⟨fun ⟨root, q, p₁, h⟩ => ⟨p₁, root, q, h⟩, fun ⟨p₁, root, q, h⟩ => ⟨root, q, p₁, h⟩⟩

theorem cone_parameter_mono {𝒞 : Cone} {g e b p₁ p₂ : ℕ} (hp : p₁ ≤ p₂)
    (h : 𝒞.exists_weighted_homogeneous_reduction_data g e b p₁) : 𝒞.exists_weighted_homogeneous_reduction_data g e b p₂ := by
  obtain ⟨root, q, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨root, q, h₁, h₂, h₃, fun p _ hp' => h₄ p (hp.trans_lt hp')⟩

theorem degree_growth_mono {𝒞 : Cone} {g e b : ℕ} {p₁ p₂ : ℕ → ℕ} (hp : ∀ d, p₁ d ≤ p₂ d)
    (h : 𝒞.polynomial_degree_growth_condition g e b p₁) : 𝒞.polynomial_degree_growth_condition g e b p₂ :=
  fun d p _ hp' => h d p ((hp d).trans_lt hp')

theorem cone_bound_mono {𝒞 : Cone} {c c' : ℕ} (hc : c ≤ c') (h : 𝒞.polynomial_complexity_bound_11 c) :
    𝒞.polynomial_complexity_bound_11 c' := by
  obtain ⟨q, hq, hsum⟩ := h
  exact ⟨q, hq, hsum.trans hc⟩

theorem exists_cone_bound (𝒞 : Cone) : ∃ c, 𝒞.polynomial_complexity_bound_11 c := by
  choose q hq using 𝒞.integral
  exact ⟨_, q, fun y _ => hq y, le_rfl⟩

theorem jacobian_level_square {𝒞 : Cone} {s : ℕ} (h : 𝒞.jacobian_level_condition s) :
    𝒞.polynomial_complexity_bound_11 (s * s) := by
  obtain ⟨-, q, -, -, -, hq, -, hη, -⟩ := h
  refine ⟨q, fun y _ => ⟨(hq y).1, (hq y).2.1⟩, ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ s fun y _ => (hq y).2.2.1).trans ?_
  exact Nat.mul_le_mul_right s ((Finset.card_le_univ _).trans hη)

theorem weierstrass_height_bound_mono {p₁ p₂ b b' c c' : ℕ} (hp : p₁ ≤ p₂) (hb : b ≤ b') (hc : c ≤ c') :
    weierstrass_height_bound p₁ b c ≤ weierstrass_height_bound p₂ b' c' :=
  max_le_max hp (add_le_add hb hc)

theorem weierstrass_height_bound_primrec : Primrec fun x : ℕ × ℕ × ℕ => weierstrass_height_bound x.1 x.2.1 x.2.2 :=
  Primrec.nat_max.comp Primrec.fst
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

theorem computable_weierstrass_height_bound : Computable fun x : ℕ × ℕ × ℕ => weierstrass_height_bound x.1 x.2.1 x.2.2 :=
  weierstrass_height_bound_primrec.to_comp

theorem primrec_polynomial_size_cutoff :
    Primrec fun x : ℕ × ℕ × ℕ => polynomial_size_cutoff x.1 x.2.1 x.2.2 :=
  Primrec.nat_max.comp Primrec.fst (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

theorem computable_polynomial_bound_15 :
    Computable fun x : ℕ × ℕ × ℕ => polynomial_size_cutoff x.1 x.2.1 x.2.2 :=
  primrec_polynomial_size_cutoff.to_comp

theorem lt_mul_matrix_size_sub_two {g : ℕ} (hg : 0 < g) : g < g * matrix_size_bound_3 g - 2 := by
  have h : 5 ≤ matrix_size_bound_3 g := by
    unfold matrix_size_bound_3
    omega
  have := Nat.mul_le_mul_left g h
  omega

theorem differential_generic_point_reduction (h_loc_10644 : polynomial_family_hypothesis_1) (hoff : exists_nonzero_witt_constant_of_weight)
    (h_le_1763 : polynomial_family_reduction) {𝒞 : Cone} {c : ℕ} (hc : 𝒞.polynomial_complexity_bound_11 c) {p : ℕ}
    [Fact p.Prime] {k D : Type} [Field k] [Infinite k] [Finite D]
    {x : D → WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) k} (hx : ∀ j, 𝒞.DifferentialGenericPoint (x j)) {g e b b' : ℕ} (hb : b ≤ b')
    (h_le_8100 : b = b' ∨ 0 < b ∨ g < e) (hp : b' + c < p) {P : 𝒞.Φ → Pol_101 k 𝒞.depth}
    (hP : 𝒞.WeightedWittForms x g (p * e + b) P) :
    ∃ P' : 𝒞.Φ → Pol_101 k 𝒞.depth, 𝒞.WeightedWittForms x g (p * e + b') P' ∧
      ∀ f, (P' f).totalDegree ≤ p * (e + 1) := by
  have hQ : ∃ Q : 𝒞.Φ → Pol_101 k 𝒞.depth, 𝒞.WeightedWittForms x g (p * e + b') Q := by
    rcases h_le_8100 with rfl | h_le_8100
    · exact ⟨P, hP⟩
    have hw : ¬ p ∣ p * e + b ∨ p * g < p * e + b := by
      refine h_le_8100.imp (fun h0 hdvd => ?_) fun has_independent_restrictions => ?_
      · have := Nat.le_of_dvd h0 ((Nat.dvd_add_right (dvd_mul_right p e)).mp hdvd)
        omega
      · have := Nat.mul_lt_mul_of_pos_left has_independent_restrictions (Fact.out : p.Prime).pos
        omega
    have h := h_le_1763 𝒞 p k D x g (p * e + b) (b' - b) P (fun j => ?_) hP
    · rwa [add_assoc, Nat.add_sub_cancel' hb] at h
    · obtain ⟨f, hf⟩ := hP.exists_ne_zero j
      exact hoff 𝒞 p k (x j) g _ (P f) (hx j).1 (hP.homogeneous f) (hP.polynomial_cost_le_iterate f) hf hw
  obtain ⟨Q, hQ⟩ := hQ
  obtain ⟨P', hP', exists_weighted_homogeneous_monic_relation⟩ := h_loc_10644 𝒞 c hc p k D x g _ Q hx hQ
  refine ⟨P', hP', fun f => (exists_weighted_homogeneous_monic_relation f).trans ?_⟩
  rw [mul_add, mul_one]
  omega

theorem weierstrass_height_estimate_of_prime_bounds (shear_error_le_max : polynomial_certificate_condition) (h_loc_24711 : weighted_degree_condition_7)
    (h_loc_10644 : polynomial_family_hypothesis_1) (hoff : exists_nonzero_witt_constant_of_weight) (h_le_1763 : polynomial_family_reduction) :
    uniform_degree_bound_condition weierstrass_height_bound := by
  intro 𝒞 g e b b' p₁ c hg ⟨root, q, scaled_root_bound, hq, h_mem_1049, hA⟩ hc hb h_le_8100 d p _ hp x hx
  obtain ⟨c₀, hc₀⟩ := shear_error_le_max 𝒞
  obtain ⟨hsep, h_loc_18644⟩ := hA p ((le_max_left _ _).trans_lt hp)
  obtain ⟨P, hP⟩ := h_loc_24711 𝒞 p _ root q g (p * e + b) c₀ scaled_root_bound hq h_mem_1049 hsep (fun ω hω => by
    obtain ⟨𝒮, 𝒜, hρ, hdim, hw⟩ := h_loc_18644 ω hω
    rw [← hdim]
    exact hc₀ p _ _ 𝒮 𝒜 _ hρ (hdim ▸ hg) hw) _ x hx
  obtain ⟨P', h, exists_weighted_homogeneous_monic_relation⟩ := differential_generic_point_reduction h_loc_10644 hoff h_le_1763 hc hx hb h_le_8100
    ((le_max_right _ _).trans_lt hp) hP
  exact ⟨P', fun f => ⟨h.homogeneous f, exists_weighted_homogeneous_monic_relation f, h.polynomial_cost_le_iterate f⟩, h.exists_ne_zero,
    fun S _ _ y hy => ⟨h.cross S y hy, h.scale S y hy⟩⟩

theorem polynomial_bound_of_weierstrass_height_1 (h : uniform_degree_bound_condition weierstrass_height_bound) :
    weighted_witt_polynomial_bound_condition polynomial_size_cutoff :=
  fun 𝒞 g e b b' p₁ s hg hA hs =>
    h 𝒞 g e b b' p₁ (s * s) hg hA (jacobian_level_square hs)

theorem weierstrass_height_bound_spec_1 (h_loc_10644 : polynomial_family_hypothesis_1) (hoff : exists_nonzero_witt_constant_of_weight)
    (h_le_1763 : polynomial_family_reduction) : weighted_witt_polynomial_growth_condition weierstrass_height_bound := by
  intro 𝒞 g e b b' c p₁ hS hc hb h_le_8100 d p _ hp x hx
  obtain ⟨P, exists_weighted_homogeneous_monic_relation, eva_108, h_loc_11455⟩ := hS d p ((le_max_left _ _).trans_lt hp) x hx
  obtain ⟨P', h, exists_weighted_homogeneous_monic_relation⟩ := differential_generic_point_reduction h_loc_10644 hoff h_le_1763 hc hx hb h_le_8100
    ((le_max_right _ _).trans_lt hp) ⟨fun f => (exists_weighted_homogeneous_monic_relation f).1, fun f => (exists_weighted_homogeneous_monic_relation f).2.2, eva_108,
      fun S _ _ y hy => (h_loc_11455 S y hy).1, fun S _ _ y hy => (h_loc_11455 S y hy).2⟩
  exact ⟨P', fun f => ⟨h.homogeneous f, exists_weighted_homogeneous_monic_relation f, h.polynomial_cost_le_iterate f⟩, h.exists_ne_zero,
    fun S _ _ y hy => ⟨h.cross S y hy, h.scale S y hy⟩⟩

end w_arith.AbelianHeights_1.ExplicitInequalities_1
