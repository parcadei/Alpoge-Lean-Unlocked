module
public import P.ResidueCongrMul_M49635
public import P.Value_M25474
public import P.SumLogBlockBoundsLe_M08688
public import P.AlmostAllPlacesEqOne_M00253

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_valuation_condition_17
open NumberField Height Module MvPolynomial AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1

open Classical in
theorem exists_finite_derivation_family {G : ℕ → ℕ} (hL : Pol_100.EquivariantRadialContraction G) (hG : Num_100 G) (S : SmoothHomogeneousPresentation) (g : ℕ) (θ : S.k)
    (hS : S.homogeneous_chart_data g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (C : Type) [Field C] [CharZero C]
    [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] (N p : ℕ) (n : Fin N → ℕ)
    (o : Fin N → Fin (S.r + 1)) (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E)
    (w : Derivation S.E C C → Fin p → C) (homogeneous_pred : ∀ i, Exceptional_1 g fun _ : Unit => lam i)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.projective_chart_condition_1 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.value_1 b (o j) (fun l => y (j, l)) D = n j • w D i) (m : ℕ) (hgm : g ≤ m)
    (hcard : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 2 ≤ m)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => theta_coordinate_products θ lam y t)
    (log_height_le_of_size_bound : ∀ i, Alg_102 m (fun t : T₀ => theta_coordinate_products θ lam y t) (theta_coordinate_products θ lam y i))
    (aev_100 : Basis (Fin T₀.card) (gen (theta_coordinate_products θ lam y)) (Derivation ℚ (gen (theta_coordinate_products θ lam y)) (gen (theta_coordinate_products θ lam y))))
    (h_loc_16134 : GeometricAuxiliaryHypotheses.admissible_multi_index (pair_of_derivation_basis (theta_coordinate_products θ lam y) aev_100) (height_index_map T₀)) (j₀ : Fin N) {e : ℕ}
    (J : Fin e → Fin T₀.card → Fin p) :
    ∃ (B : Finset (Fin T₀.card → gen (theta_coordinate_products θ lam y))) (𝒢 : Finset (gen (theta_coordinate_products θ lam y))),
      B.card ≤ G^[20] m ∧
      (∀ β ∈ B, (∀ i, Quo_100 2 (pair_of_derivation_basis (theta_coordinate_products θ lam y) aev_100).x (β i)) ∧
        (pair_of_derivation_basis (theta_coordinate_products θ lam y) aev_100).der_117 β ≠ 0) ∧
      Field.subgroup_growth_condition (G^[20] m) ((pair_of_derivation_basis (theta_coordinate_products θ lam y) aev_100).x ∘ height_index_map T₀) 𝒢 ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint (gen (theta_coordinate_products θ lam y)) F), (∀ t ∈ 𝒢, t ∈ z.A) →
        (∀ b, (pair_of_derivation_basis (theta_coordinate_products θ lam y) aev_100).x b ∈ z.A) →
        (∃ s, z.val (row_100 S θ lam y hθ n o j₀ aev_100 (J s)) ≠ 0) → ∀ T : Finset (FinitePlace F),
        (∀ v ∉ T, ∃ j, finite_place_coordinate_condition_1 S.ω.Λ v fun l => z.val (exi_109 S θ lam y j l)) →
        ∃ (a : InfinitePlace F → B) (b : FinitePlace F → B),
          logHeight (fun s => z.val (row_100 S θ lam y hθ n o j₀ aev_100 (J s))) ≤
            adelic_height (fun β : B => z.val ((pair_of_derivation_basis (theta_coordinate_products θ lam y) aev_100).der_117 (β : Fin T₀.card → gen (theta_coordinate_products θ lam y))))
              (fun β i => z.val ((β : Fin T₀.card → gen (theta_coordinate_products θ lam y)) i)) a b +
            ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) + G^[20] (m + finrank ℚ F) := by
  obtain ⟨_, hD, -⟩ := id hS
  have hr : S.r + 1 ≤ g := hD.2.2.2.1
  have h_le_6218 : S.ω.g ≤ g := hD.2.2.2.2.2.1
  obtain ⟨h_le_2768, h_loc_10351, h_loc_15553⟩ := homogeneous_size_bound_of_contraction hL hG S g θ hS hθ C N p n o y lam homogeneous_pred
    (fun j => ⟨(hy j).1, (hy j).2.1, (hy j).2.2.1⟩) m hgm hcard T₀ hind log_height_le_of_size_bound aev_100 h_loc_16134
  refine ⟨frames S θ lam y aev_100, specialization_at_marked_point S θ lam y hθ n aev_100, h_le_2768,
    fun β hβ => ⟨h_loc_10351 β hβ, (Finset.mem_filter.1 hβ).2⟩, h_loc_15553, ?_⟩
  intro F _ _ z h_analytic_18 hxA ⟨s₀, hs₀⟩ T hT
  have hx : ∀ b, exists_embedding_tensor_retraction (theta_coordinate_products θ lam y) b ∈ z.A := hxA
  have hy' : ∀ j, 0 < n j ∧ S.ω.projective_chart_condition_1 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.value_1 b (o j) (fun l => y (j, l)) D = n j • w D i :=
    fun j => ⟨(hy j).1, (hy j).2.2.1, (hy j).2.2.2⟩
  have h_loc_5377 : theta_product_generator S θ lam y hθ ∈ z.A := h_analytic_18 _ (by simp [specialization_at_marked_point])
  have h_ne_208 : z.val (exi_109 S θ lam y j₀ (o j₀)) = 1 := by
    rw [show exi_109 S θ lam y j₀ (o j₀) = 1 from Subtype.ext (hy j₀).2.2.1.2.1, val_100]
  set subspace_discrepancy : Fin e → F := fun s => z.val (row_100 S θ lam y hθ n o j₀ aev_100 (J s))
  set PB : (F → ℝ) → ℝ := fun f => tuple_max_one_pow_prod f g (theta_point_coordinates S θ lam y hθ z)
  have h_loc_24806 : ∀ f, 0 ≤ PB f := fun f => Finset.prod_nonneg fun q _ =>
    pow_nonneg ((zero_le_one).trans (le_max_left _ _)) _
  have h_loc_24867 : ∀ (j : Fin N) (b : Fin (S.r + 1)) (τ : Fin T₀.card → Fin (S.r + 1)) (ε : Fin (S.r + 1) → Fin 2) i,
      thr_101 S θ lam y j b (τ i) (ε (τ i)) ∈ derivation_minor_term S θ lam y := fun j b τ ε i =>
    Finset.mem_image.2 ⟨(j, b, τ i, ε (τ i)), Finset.mem_univ _, rfl⟩
  have hframe : ∀ (j : Fin N) (b : Fin (S.r + 1)) (τ : Fin T₀.card → Fin (S.r + 1)) (ε : Fin (S.r + 1) → Fin 2),
      z.val (derivation_divergence S θ lam y aev_100 fun i => thr_101 S θ lam y j b (τ i) (ε (τ i))) ≠ 0 →
      (fun i => thr_101 S θ lam y j b (τ i) (ε (τ i))) ∈ frames S θ lam y aev_100 := fun j b τ ε h =>
    (theta_derivation_basis_relation S θ lam y hθ n aev_100 _ (h_loc_24867 j b τ ε)
      fun h0 => h (by rw [h0, place_val_zero])).1
  have h_loc_18208 : ∀ (f : F → ℝ) (K L : ℝ), f (subspace_discrepancy s₀) ≤ K * L → 0 < f (subspace_discrepancy s₀) → L ≠ 0 := by
    intro f K L h1 h2 h3
    rw [h3, mul_zero] at h1
    linarith
  set h_loc_2416 : Fin (S.r + 1) → Fin (S.r + 1) → Fin 2 := fun b l =>
    if l ∉ S.ω.Λ b ∧ z.val (exi_109 S θ lam y j₀ l) = 0 then 1 else 0 with h_loc_14761
  have h_mem_1911 : ∀ b, ∀ l ∈ S.ω.Λ b, h_loc_2416 b l = 0 := fun b l hl => by simp [h_loc_14761, hl]
  have h_ne_zero_761 : ∀ b, z.val (exi_109 S θ lam y j₀ b) ≠ 0 → ∀ l,
      z.val (thr_101 S θ lam y j₀ b l (h_loc_2416 b l)) ≠ 0 := by
    intro b hb l
    rw [theta_coordinate_derivation_specialization S θ lam y hθ n aev_100 z h_analytic_18 hx j₀ b l _ hb]
    by_cases hl : l ∈ S.ω.Λ b
    · rw [h_mem_1911 b l hl]
      simpa using div_ne_zero (theta_coordinate_specialization S θ lam y g hS hθ o (fun j => (hy j).2.2.1) z h_loc_5377
        hx j₀ b hb l hl) hb
    · by_cases h0 : z.val (exi_109 S θ lam y j₀ l) = 0
      · simp [h_loc_14761, hl, h0]
      · simpa [h_loc_14761, hl, h0] using div_ne_zero h0 hb
  have h_ne_zero_410 : ∀ b, z.val (exi_109 S θ lam y j₀ b) ≠ 0 → ∀ l ∉ S.ω.Λ b,
      z.val (thr_101 S θ lam y j₀ b l (h_loc_2416 b l)) ≠ 0 := fun b hb l _ => h_ne_zero_761 b hb l
  have hmax : ∀ f : F → ℝ, f 1 = 1 → f 0 = 0 →
      ∃ b, z.val (exi_109 S θ lam y j₀ b) ≠ 0 ∧
        ∀ l, f (z.val (exi_109 S θ lam y j₀ l)) ≤ f (z.val (exi_109 S θ lam y j₀ b)) := by
    intro f h1 h_loc_19828
    obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image Finset.univ
      (fun b => f (z.val (exi_109 S θ lam y j₀ b))) Finset.univ_nonempty
    refine ⟨b, fun h0 => ?_, fun l => hbmax l (Finset.mem_univ _)⟩
    have := hbmax (o j₀) (Finset.mem_univ _)
    rw [h_ne_208, h1, h0, h_loc_19828] at this
    linarith
  set A : ℕ := ((S.r + 1) * 2 * (S.ω.g + 1) * 2 ^ g) ^ T₀.card with h_arg_14139
  have hinf : ∀ v : InfinitePlace F, ∃ β ∈ frames S θ lam y aev_100, ∀ s,
      v (subspace_discrepancy s) ≤ ((A : ℝ) * PB (fun x => v x) ^ T₀.card) * v (z.val (derivation_divergence S θ lam y aev_100 β)) := by
    intro v
    obtain ⟨b, hb, hbmax⟩ := hmax (fun x => v x) (map_one v) (map_zero v)
    have hvb : 0 < v (z.val (exi_109 S θ lam y j₀ b)) := (InfinitePlace.pos_iff (w := v)).2 hb
    have log_height_rat_cast_le_1 : ∀ l, v (z.val (exi_109 S θ lam y j₀ l) / z.val (exi_109 S θ lam y j₀ b)) ≤ 1 := fun l => by
      rw [map_div₀, div_le_one hvb]; exact hbmax l
    have hcc := fun i l => theta_monomial_specialization S θ lam y g hS hθ n aev_100 z h_analytic_18 hx j₀ b hb v log_height_rat_cast_le_1 i l
    have hg2 : ∀ l, v (if l ∈ S.ω.Λ b then 1 else z.val (thr_101 S θ lam y j₀ b l (h_loc_2416 b l))) ≤ 2 := by
      intro l
      split_ifs
      · rw [map_one]; norm_num
      · rw [theta_coordinate_derivation_specialization S θ lam y hθ n aev_100 z h_analytic_18 hx j₀ b l _ hb]
        refine (AbsoluteValue.add_le v.1 _ _).trans ?_
        show v _ + v _ ≤ 2
        rw [InfinitePlace.map_natCast]
        have : ((h_loc_2416 b l : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 (h_loc_2416 b l).isLt
        linarith [log_height_rat_cast_le_1 l]
    have hB0 : 0 ≤ (S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2 := by
      have := h_loc_24806 (fun x => v x); positivity
    have ha : ∀ (s : Fin e) (τ : Fin T₀.card → Fin (S.r + 1)), v ((n j₀ : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (theta_product_generator_2 S θ lam y hθ j₀ b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (thr_101 S θ lam y j₀ b (τ i) (h_loc_2416 b (τ i))))) ≤
        ((S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2) ^ T₀.card := by
      intro s τ
      rw [map_mul, map_pow, map_inv₀, InfinitePlace.map_natCast, map_prod]
      have hn1 : ((n j₀ : ℝ))⁻¹ ^ T₀.card ≤ 1 :=
        pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast (hy j₀).1))
      have height_bound_prod : ∏ i, v (z.val (theta_product_generator_2 S θ lam y hθ j₀ b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (thr_101 S θ lam y j₀ b (τ i) (h_loc_2416 b (τ i))))) ≤
          ((S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2) ^ T₀.card := by
        rw [← Fin.prod_const]
        refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg _ _) fun i _ => ?_
        rw [map_mul]
        exact mul_le_mul (hcc _ _) (hg2 _) (apply_nonneg _ _) (by have := h_loc_24806 (fun x => v x); positivity)
      calc ((n j₀ : ℝ))⁻¹ ^ T₀.card * _ ≤ 1 * _ :=
            mul_le_mul hn1 height_bound_prod (Finset.prod_nonneg fun i _ => apply_nonneg _ _) zero_le_one
        _ = _ := one_mul _
    have hloc : ∀ s, subspace_discrepancy s = ∑ τ : Fin T₀.card → Fin (S.r + 1), ((n j₀ : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (theta_product_generator_2 S θ lam y hθ j₀ b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (thr_101 S θ lam y j₀ b (τ i) (h_loc_2416 b (τ i))))) *
        z.val (derivation_divergence S θ lam y aev_100 fun i => thr_101 S θ lam y j₀ b (τ i) (h_loc_2416 b (τ i))) := fun s => by
      have h0 := exists_theta_chart_derivation_relations S θ lam y hθ n o w hy' j₀ aev_100 (J s) z
      have h1 := h0 h_analytic_18 j₀ b hb
      have h2 := h1 (h_loc_2416 b) (h_mem_1911 b)
      have h := h2 (h_ne_zero_410 b hb)
      convert h using 4
    obtain ⟨τ, hτ⟩ := valuation_approximation_property_1.exists_dominating_linear_form (S := Fin e)
      (Θ := Fin T₀.card → Fin (S.r + 1)) v subspace_discrepancy
      (fun s τ => (n j₀ : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (theta_product_generator_2 S θ lam y hθ j₀ b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (thr_101 S θ lam y j₀ b (τ i) (h_loc_2416 b (τ i)))))
      (fun τ => z.val (derivation_divergence S θ lam y aev_100 fun i => thr_101 S θ lam y j₀ b (τ i) (h_loc_2416 b (τ i))))
      (((S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2) ^ T₀.card) ha hloc
    have hK : (Fintype.card (Fin T₀.card → Fin (S.r + 1)) : ℝ) *
        ((S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2) ^ T₀.card ≤ (A : ℝ) * PB (fun x => v x) ^ T₀.card := by
      have := h_loc_24806 (fun x => v x)
      simp only [h_arg_14139, Fintype.card_fun, Fintype.card_fin]
      push_cast
      rw [← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ ((S.r : ℝ) + 1) * 2)
        (by positivity : (0 : ℝ) ≤ 2 ^ g)) this]
    refine ⟨_, hframe j₀ b τ (h_loc_2416 b) fun h0 => ?_, fun s => (hτ s).trans
      (mul_le_mul_of_nonneg_right hK (apply_nonneg _ _))⟩
    have h1 := hτ s₀
    rw [h0, map_zero, mul_zero] at h1
    exact absurd ((InfinitePlace.pos_iff (w := v)).2 hs₀) (not_lt.2 h1)
  have log_height_nat_cast_le_finrank_mul : ∀ (ν : FinitePlace F) (k : ℕ), ν (k : F) ≤ 1 := fun ν k =>
    valuation_approximation_property_1.finite_place_le_one_of_is_integral ν
      (by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (k : ℤ)))
  set padic_matrix_set_transform : FinitePlace F → ℝ := fun ν => ((∏ j, (ν (n j : F))⁻¹) * PB (fun x => ν x)) ^ T₀.card
  have h_loc_22563 : ∀ (ν : FinitePlace F) j, 1 ≤ (ν (n j : F))⁻¹ := fun ν j => by
    have hpos : 0 < ν (n j : F) := (FinitePlace.pos_iff (w := ν)).2 (Nat.cast_ne_zero.2 (hy j).1.ne')
    exact (one_le_inv₀ hpos).2 (log_height_nat_cast_le_finrank_mul ν _)
  have hnle : ∀ (ν : FinitePlace F) j, (ν (n j : F))⁻¹ ≤ ∏ j', (ν (n j' : F))⁻¹ := by
    intro ν j
    calc (ν (n j : F))⁻¹ = ∏ j', if j' = j then (ν (n j' : F))⁻¹ else 1 := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun j' _ => by split_ifs <;> positivity) fun j' _ => by
          split_ifs with h
          · exact le_rfl
          · exact h_loc_22563 ν j'
  have h_le_5907 : ∀ ν, 0 ≤ padic_matrix_set_transform ν := fun ν => pow_nonneg (mul_nonneg (Finset.prod_nonneg fun j _ =>
    inv_nonneg.2 (apply_nonneg _ _)) (h_loc_24806 _)) _
  have hgen : ∀ (ν : FinitePlace F) (j : Fin N) (b : Fin (S.r + 1)), z.val (exi_109 S θ lam y j b) ≠ 0 →
      (∀ l, ν (z.val (exi_109 S θ lam y j l) / z.val (exi_109 S θ lam y j b)) ≤ 1) →
      ∀ ε : Fin (S.r + 1) → Fin 2, (∀ l ∈ S.ω.Λ b, ε l = 0) →
      (∀ l, z.val (thr_101 S θ lam y j b l (ε l)) ≠ 0) →
      ∃ τ : Fin T₀.card → Fin (S.r + 1), (fun i => thr_101 S θ lam y j b (τ i) (ε (τ i))) ∈ frames S θ lam y aev_100 ∧
        ∀ s, ν (subspace_discrepancy s) ≤ padic_matrix_set_transform ν *
          ν (z.val (derivation_divergence S θ lam y aev_100 fun i => thr_101 S θ lam y j b (τ i) (ε (τ i)))) := by
    intro ν j b hb log_height_rat_cast_le_1 ε hε0 h_loc_9653
    have hloc : ∀ s, subspace_discrepancy s = ∑ τ : Fin T₀.card → Fin (S.r + 1), ((n j : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (theta_product_generator_2 S θ lam y hθ j b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (thr_101 S θ lam y j b (τ i) (ε (τ i))))) *
        z.val (derivation_divergence S θ lam y aev_100 fun i => thr_101 S θ lam y j b (τ i) (ε (τ i))) := fun s => by
      have h0 := exists_theta_chart_derivation_relations S θ lam y hθ n o w hy' j₀ aev_100 (J s) z
      have h := h0 h_analytic_18 j b hb ε hε0 (fun l _ => h_loc_9653 l)
      convert h using 4
    have level_ne_one : ∀ l, ν (if l ∈ S.ω.Λ b then 1 else z.val (thr_101 S θ lam y j b l (ε l))) ≤ 1 := by
      intro l
      split_ifs
      · rw [map_one]
      · rw [theta_coordinate_derivation_specialization S θ lam y hθ n aev_100 z h_analytic_18 hx j b l _ hb]
        exact (FinitePlace.add_le ν _ _).trans (max_le (log_height_rat_cast_le_1 l) (log_height_nat_cast_le_finrank_mul ν _))
    have ha : ∀ (s : Fin e) (τ : Fin T₀.card → Fin (S.r + 1)), ν ((n j : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (theta_product_generator_2 S θ lam y hθ j b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (thr_101 S θ lam y j b (τ i) (ε (τ i))))) ≤ padic_matrix_set_transform ν := by
      intro s τ
      rw [map_mul, map_pow, map_inv₀, map_prod]
      show _ ≤ ((∏ j, (ν (n j : F))⁻¹) * PB (fun x => ν x)) ^ T₀.card
      rw [mul_pow]
      refine mul_le_mul (pow_le_pow_left₀ (inv_nonneg.2 (apply_nonneg _ _)) (hnle ν j) _) ?_
        (Finset.prod_nonneg fun i _ => apply_nonneg _ _)
        (pow_nonneg (Finset.prod_nonneg fun j _ => inv_nonneg.2 (apply_nonneg _ _)) _)
      rw [← Fin.prod_const]
      refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg _ _) fun i _ => ?_
      rw [map_mul]
      calc _ ≤ PB (fun x => ν x) * 1 :=
            mul_le_mul (theta_product_specialization S θ lam y g hS hθ n aev_100 z h_analytic_18 hx j b hb ν log_height_rat_cast_le_1 _ _) (level_ne_one _)
              (apply_nonneg _ _) (h_loc_24806 _)
        _ = _ := mul_one _
    obtain ⟨τ, hτ⟩ := absolute_value_linear_combination_bound (ι := Fin e)
      (Θ := Fin T₀.card → Fin (S.r + 1)) ν subspace_discrepancy
      (fun s τ => (n j : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (theta_product_generator_2 S θ lam y hθ j b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (thr_101 S θ lam y j b (τ i) (ε (τ i)))))
      (fun τ => z.val (derivation_divergence S θ lam y aev_100 fun i => thr_101 S θ lam y j b (τ i) (ε (τ i))))
      (padic_matrix_set_transform ν) (h_le_5907 ν) ha hloc
    refine ⟨τ, hframe j b τ ε fun h0 => ?_, hτ⟩
    have h1 := hτ s₀
    rw [h0, map_zero, mul_zero] at h1
    exact absurd ((FinitePlace.pos_iff (w := ν)).2 hs₀) (not_lt.2 h1)
  have hfin : ∀ ν : FinitePlace F, ∃ β ∈ frames S θ lam y aev_100,
      (∀ s, ν (subspace_discrepancy s) ≤ padic_matrix_set_transform ν * ν (z.val (derivation_divergence S θ lam y aev_100 β))) ∧ (∀ i, z.val (β i) ≠ 0) ∧
        (ν ∉ T → ∀ i, ν (z.val (β i)) = 1) := by
    intro ν
    by_cases h_loc_6336 : ν ∈ T
    · obtain ⟨b, hb, hbmax⟩ := hmax (fun x => ν x) (map_one ν) (map_zero ν)
      have h_loc_16993 : 0 < ν (z.val (exi_109 S θ lam y j₀ b)) := (FinitePlace.pos_iff (w := ν)).2 hb
      have log_height_rat_cast_le_1 : ∀ l, ν (z.val (exi_109 S θ lam y j₀ l) / z.val (exi_109 S θ lam y j₀ b)) ≤ 1 := fun l => by
        rw [map_div₀, div_le_one h_loc_16993]; exact hbmax l
      obtain ⟨τ, h_le_6863, hτ⟩ := hgen ν j₀ b hb log_height_rat_cast_le_1 (h_loc_2416 b) (h_mem_1911 b) (h_ne_zero_761 b hb)
      exact ⟨_, h_le_6863, hτ, fun i => h_ne_zero_761 b hb _, fun h => absurd h_loc_6336 h⟩
    · obtain ⟨j, b, hΛ, hb, h_le_7574⟩ := hT ν h_loc_6336
      have h_loc_16993 : 0 < ν (z.val (exi_109 S θ lam y j b)) := (FinitePlace.pos_iff (w := ν)).2 hb
      have log_height_rat_cast_le_1 : ∀ l, ν (z.val (exi_109 S θ lam y j l) / z.val (exi_109 S θ lam y j b)) ≤ 1 := fun l => by
        rw [map_div₀, div_le_one h_loc_16993]; exact h_le_7574 l
      set ε : Fin (S.r + 1) → Fin 2 := fun l =>
        if ν (z.val (exi_109 S θ lam y j l) / z.val (exi_109 S θ lam y j b)) = 1 then 0 else 1
      have hunit : ∀ l, ν (z.val (exi_109 S θ lam y j l) / z.val (exi_109 S θ lam y j b) + ((ε l : ℕ) : F)) = 1 := by
        intro l
        by_cases h : ν (z.val (exi_109 S θ lam y j l) / z.val (exi_109 S θ lam y j b)) = 1
        · have h0 : ε l = 0 := if_pos h
          rw [h0, Fin.val_zero, Nat.cast_zero, add_zero]
          exact h
        · have hlt := lt_of_le_of_ne (log_height_rat_cast_le_1 l) h
          have h0 : ε l = 1 := if_neg h
          rw [h0, Fin.val_one, Nat.cast_one]
          have h1 := FinitePlace.add_le ν (z.val (exi_109 S θ lam y j l) / z.val (exi_109 S θ lam y j b)) 1
          have h2 := FinitePlace.add_le ν (z.val (exi_109 S θ lam y j l) / z.val (exi_109 S θ lam y j b) + 1)
            (-(z.val (exi_109 S θ lam y j l) / z.val (exi_109 S θ lam y j b)))
          rw [map_one] at h1
          rw [show z.val (exi_109 S θ lam y j l) / z.val (exi_109 S θ lam y j b) + 1 +
            -(z.val (exi_109 S θ lam y j l) / z.val (exi_109 S θ lam y j b)) = 1 by ring, map_one,
            map_neg_eq_map] at h2
          exact le_antisymm (h1.trans (max_le hlt.le le_rfl))
            (not_lt.1 fun hc => absurd h2 (not_le.2 (max_lt hc hlt)))
      have h_loc_9653 : ∀ l, z.val (thr_101 S θ lam y j b l (ε l)) ≠ 0 := fun l h0 => by
        have h1 := hunit l
        rw [← theta_coordinate_derivation_specialization S θ lam y hθ n aev_100 z h_analytic_18 hx j b l _ hb, h0, map_zero] at h1
        exact zero_ne_one h1
      obtain ⟨τ, h_le_6863, hτ⟩ := hgen ν j b hb log_height_rat_cast_le_1 ε (fun l hl => by rw [hΛ] at hl; simp at hl) h_loc_9653
      refine ⟨_, h_le_6863, hτ, fun i => h_loc_9653 _, fun _ i => ?_⟩
      show ν (z.val (thr_101 S θ lam y j b (τ i) (ε (τ i)))) = 1
      rw [theta_coordinate_derivation_specialization S θ lam y hθ n aev_100 z h_analytic_18 hx j b _ _ hb]
      exact hunit _
  choose h_loc_3337 h_mem_1336 h_le_8262 using hinf
  choose h_loc_2897 h_loc_12144 h_le_5319 eva_108 hunit using hfin
  refine ⟨fun v => ⟨h_loc_3337 v, h_mem_1336 v⟩, fun ν => ⟨h_loc_2897 ν, h_loc_12144 ν⟩, ?_⟩
  have h_loc_11165 := hcard
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h_loc_11165
  have par_101 : 2 ≤ m := by omega
  have hκ : Fintype.card (Option (Fin p × Fin S.ω.g)) ≤ m := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; omega
  have hd : T₀.card ≤ m := (Finset.card_le_univ T₀).trans (by rw [Fintype.card_option, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; omega)
  have hN : N ≤ m := (Nat.le_mul_of_pos_right N (by omega : 0 < S.r + 1)).trans (by omega)
  have hA : 1 ≤ A ∧ A ≤ (2 ^ (m + 2) * m ^ 2) ^ m := by
    have hbase : (S.r + 1) * 2 * (S.ω.g + 1) * 2 ^ g ≤ 2 ^ (m + 2) * m ^ 2 := by
      have h1 : S.r + 1 ≤ m := hr.trans hgm
      have h2 : S.ω.g + 1 ≤ 2 * m := by omega
      have h3 : 2 ^ g ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hgm
      calc (S.r + 1) * 2 * (S.ω.g + 1) * 2 ^ g ≤ m * 2 * (2 * m) * 2 ^ m := by gcongr
        _ = 2 ^ (m + 2) * m ^ 2 := by ring
    have hm0 : 0 < m := by omega
    exact ⟨Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by positivity)),
      (Nat.pow_le_pow_left hbase _).trans (Nat.pow_le_pow_right (by positivity) hd)⟩
  have h_le_1116 : ∀ ia, theta_product_generator_1 S θ lam y ia ∈ z.A := fun ia => h_analytic_18 _ (by simp [specialization_at_marked_point])
  obtain ⟨h_arg_5600, h_arg_13421, hlo_134, hbound⟩ := sum_log_block_bounds_le hL hG (theta_point_coordinates S θ lam y hθ z) g m T₀.card N A n
    (exceptional_theta_specialization S θ lam y g hS hθ homogeneous_pred z h_loc_5377 h_le_1116) par_101 hκ hgm hd hN
    (fun j => ⟨(hy j).1, (hy j).2.1.trans hgm⟩) hA
  have h_loc_14536 := ArithmeticExtensions_2.place_family_estimate subspace_discrepancy s₀ hs₀
    (fun β : frames S θ lam y aev_100 =>
      z.val ((pair_of_derivation_basis (theta_coordinate_products θ lam y) aev_100).der_117 (β : Fin T₀.card → gen (theta_coordinate_products θ lam y))))
    (fun β i => z.val ((β : Fin T₀.card → gen (theta_coordinate_products θ lam y)) i))
    (fun v => ⟨h_loc_3337 v, h_mem_1336 v⟩) (fun ν => ⟨h_loc_2897 ν, h_loc_12144 ν⟩)
    (fun v h0 => absurd ((InfinitePlace.pos_iff (w := v)).2 hs₀)
      (not_lt.2 (by have h1 := h_le_8262 v s₀; rw [show z.val (derivation_divergence S θ lam y aev_100 (h_loc_3337 v)) = 0 from h0,
        map_zero, mul_zero] at h1; exact h1)))
    (fun ν h0 => absurd ((FinitePlace.pos_iff (w := ν)).2 hs₀)
      (not_lt.2 (by have h1 := h_le_5319 ν s₀; rw [show z.val (derivation_divergence S θ lam y aev_100 (h_loc_2897 ν)) = 0 from h0,
        map_zero, mul_zero] at h1; exact h1)))
    (fun ν t => eva_108 ν t)
    (fun v => (A : ℝ) * PB (fun x => v x) ^ T₀.card) h_arg_5600 h_le_8262 padic_matrix_set_transform h_arg_13421 hlo_134 h_le_5319
  have hbound' : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((A : ℝ) * PB (fun x => v x) ^ T₀.card) +
      ∑ᶠ ν : FinitePlace F, Real.log (padic_matrix_set_transform ν) ≤ G^[20] (m + finrank ℚ F) := hbound
  have step : ∀ {a b c d u t : ℝ}, b + c ≤ t → d ≤ u → a + b + c + d ≤ a + u + t := by
    intros; linarith
  refine le_trans h_loc_14536 (step hbound' ?_)
  rw [finsum_eq_sum_of_support_subset _ (s := T) ?_]
  · refine Finset.sum_le_sum fun ν _ => ?_
    split_ifs
    · exact le_rfl
    · exact Real.log_natCast_nonneg _
  · intro ν hν
    by_contra h_loc_6336
    exact hν (if_neg (by push_neg; exact hunit ν h_loc_6336))

end Corollaries_1.LogCotangent_1.number_field_valuation_condition_17
