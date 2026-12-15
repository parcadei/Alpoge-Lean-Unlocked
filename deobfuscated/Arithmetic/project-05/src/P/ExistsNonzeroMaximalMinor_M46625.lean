module
public import P.TowerConstants_M84017
public import P.MulHeightAlgebraMapEqPowFinrank_M50812

@[expose] public section

noncomputable section

namespace w_arith.V.weighted_order_bound.Moc_101.is_empty_exceptional_family
open NumberField Module AbcStatement_1 Filter Matrix Height

theorem height_rat_cast {F : Type} [Field F] [NumberField F] (q : ℚ) : ht (q : F) = ht q := by
  have weierstrass_root_parameters : (fun k => algebraMap ℚ F (![q, 1] k)) = ![(q : F), 1] := by
    funext k
    fin_cases k <;> simp
  have hmul : mulHeight₁ (q : F) = mulHeight₁ q ^ finrank ℚ F := by
    rw [mulHeight₁_eq_mulHeight, mulHeight₁_eq_mulHeight, ← weierstrass_root_parameters, w_arith.Roth_1.Subspace_1.mul_height_algebra_map_eq_pow_finrank_1]
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  simp only [ht, logHeight₁_eq_log_mulHeight₁, hmul, Real.log_pow, finrank_self, Nat.cast_one, div_one]
  field_simp

theorem galois_coordinate_change {F Φ σ τ : Type} [Field F] [Fintype Φ] [Fintype σ] {ℓ : σ → F} {m : Φ → σ → F}
    {Q : Φ → F → Prop} (h : linear_constraint_condition ℓ m Q) (E : τ → σ → F) {galois_coordinate_eq : τ → F} {m' : Φ → τ → F}
    (hℓ : ∀ a, galois_coordinate_eq a = ∑ b, E a b * ℓ b) (hm : ∀ φ a, m' φ a = ∑ b, E a b * m φ b) : linear_constraint_condition galois_coordinate_eq m' Q := by
  obtain ⟨γ, hγ, hQ⟩ := h
  refine ⟨γ, fun a => ?_, hQ⟩
  simp only [hℓ, hγ, hm, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem weighted_moment_linear_transform {F Φ σ τ : Type} [Field F] [NumberField F] [Fintype Φ] [Fintype σ] {N : ℕ} {x : F}
    {ℓ : σ → F} {f : Φ → F} {m : Φ → σ → F} (h : weighted_moment_condition N x ℓ f m) (E : τ → σ → F) {galois_coordinate_eq : τ → F}
    {m' : Φ → τ → F} (hℓ : ∀ a, galois_coordinate_eq a = ∑ b, E a b * ℓ b) (hm : ∀ φ a, m' φ a = ∑ b, E a b * m φ b) :
    weighted_moment_condition N x galois_coordinate_eq f m' :=
  ⟨fun v => galois_coordinate_change (h.1 v) E hℓ hm, fun w => galois_coordinate_change (h.2 w) E hℓ hm⟩

theorem prime_weight_bound_reindex {Φ σ τ : Type} {E : Finset Nat.Primes} {Λ : ℝ} {f : Φ → ℚ} {m : Φ → σ → ℚ}
    (h : rational_prime_weight_bound E Λ f m) (I : τ → σ) : rational_prime_weight_bound E Λ f fun φ a => m φ (I a) := by
  refine ⟨fun φ a => h.1 φ (I a), fun q => ?_⟩
  obtain ⟨ρ, hρ, h_loc_4894, hm⟩ := h.2 q
  exact ⟨ρ ∘ I, fun hq => by rw [hρ hq]; rfl, fun a => h_loc_4894 (I a), fun φ a => hm φ (I a)⟩

theorem exists_nonzero_maximal_minor {L : Type} [Field L] {s n : ℕ} (M : Matrix (Fin s) (Fin n) L)
    (hM : ∀ g, M *ᵥ g = 0 → g = 0) : ∃ I : Fin n → Fin s, (M.submatrix I id).det ≠ 0 := by
  classical
  have hcols : LinearIndependent L M.col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have house_zero_2 : M *ᵥ g = 0 := by
      rw [← hg]
      ext b
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col, mul_comm]
    exact congrFun (hM g house_zero_2)
  have hrank : M.rank = n := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hcols, Fintype.card_fin]
  obtain ⟨κ, a, ha, hlo_136, hind⟩ := exists_linearIndependent' L M.row
  have : Finite κ := Finite.of_injective a ha
  let := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n := by
    rw [← finrank_span_eq_card hind, hlo_136, ← Matrix.rank_eq_finrank_span_row, hrank]
  let σ : Fin n ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ σ, ?_⟩
  have hli : LinearIndependent L (M.submatrix (a ∘ σ) id).row := hind.comp σ σ.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at hli
  exact hli.ne_zero

theorem eq_zero_of_minor_det_ne_zero {L : Type} [Field L] {s n : ℕ} {M : Matrix (Fin s) (Fin n) L}
    {I : Fin n → Fin s} (hI : (M.submatrix I id).det ≠ 0) (g : Fin n → L) (hg : M *ᵥ g = 0) : g = 0 := by
  refine Matrix.eq_zero_of_mulVec_eq_zero hI ?_
  ext a
  have := congrFun hg (I a)
  simpa [Matrix.mulVec, dotProduct] using this

theorem eq_zero_of_independent_columns {L : Type} [Field L] {s n : ℕ} {M : Matrix (Fin s) (Fin n) L}
    (h : LinearIndependent L fun l b => M b l) (g : Fin n → L) (hg : M *ᵥ g = 0) : g = 0 := by
  rw [Fintype.linearIndependent_iff] at h
  funext l
  refine h g ?_ l
  rw [← hg]
  ext b
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem eventually_val_sum_mul (values : directional_derivative_nonneg_criterion.ded_100) {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type}
    [∀ i, Field (F i)] [∀ i, NumberField (F i)] (𝔸 : NumberFieldLimitModel U J F) {σ : Type} [Fintype σ] (x y : σ → 𝔸.L) :
    ∀ᶠ i in U, 𝔸.val i (∑ b, x b * y b) = ∑ b, 𝔸.val i (x b) * 𝔸.val i (y b) := by
  have hs := ((values U J F 𝔸).2.2.2.2.2.1 σ Finset.univ fun b => x b * y b)
  have hm : ∀ᶠ i in U, ∀ b, 𝔸.val i (x b * y b) = 𝔸.val i (x b) * 𝔸.val i (y b) :=
    eventually_all.2 fun b => 𝔸.val_mul (x b) (y b)
  filter_upwards [hs, hm] with i hi hmi
  rw [hi.1]
  exact Finset.sum_congr rfl fun b _ => hmi b

end w_arith.V.weighted_order_bound.Moc_101.is_empty_exceptional_family

namespace w_arith.V.weighted_order_bound.Moc_101
open NumberField Module AbcStatement_1 Filter Matrix is_empty_exceptional_family

set_option maxHeartbeats 1000000 in
theorem exceptional_family_empty : is_empty_exceptional_family := by
  classical
  intro base_scheme values points is_algebraic_of_is_integral_adjoin tower_1 number_field_extension_data expansion free sum P 𝒰 d ε hε
  refine ⟨fun V => ?_⟩
  obtain ⟨h_arg_2351⟩ := base_scheme V.U V.J (fun _ => ℚ) V.tendsto
  let 𝒮 : SmoothHomogeneousPresentation := ⟨V.U, V.J, V.tendsto, h_arg_2351, fun _ => ∅, 0, by simp⟩
  obtain ⟨j, hj, halg⟩ := is_algebraic_of_is_integral_adjoin V.U V.J V.F d h_arg_2351 V.𝔸 V.tendsto V.degree
  have hfg : (⊤ : IntermediateField ℚ P.K).FG :=
    ⟨Finset.univ.image P.x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact P.integral_comparison_eq⟩
  obtain ⟨X, K₁, _, _, _, 𝒯, ι₀, ι₁, hκ, hι, hj₁, hD⟩ := tower_1 𝒮 V.𝔸.L j P.K V.ι hfg halg
  obtain ⟨n, B, _, t, u, A, S, G₁, N₁, hli, hA, hS, hbound⟩ := number_field_extension_data P 𝒰 X.K K₁ X.s 𝒯 ι₀
  obtain ⟨Φ, G₂, N₂, hN₂, hΦ, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ :=
    expansion X.K K₁ X.s 𝒯 (Finset.univ.image fun p : B × Fin n => u p.1 p.2)
  obtain ⟨C, hC⟩ := sum n N₂ Φ.card hN₂
  set η : ℝ := ε / (8 * ((d : ℝ) + 1) * ((n : ℝ) + 1)) with h_arg_1263
  have hη : 0 < η := by positivity
  have h_le_7698 : η * (8 * ((d : ℝ) + 1) * ((n : ℝ) + 1)) = ε := by rw [h_arg_1263]; field_simp
  set ε' : ℝ := ε / (4 * ((d : ℝ) + 1) * ((S.card : ℝ) + 1)) with h_arg_12539
  have hε' : 0 < ε' := by positivity
  have h_loc_12825 : ε' * (4 * ((d : ℝ) + 1) * ((S.card : ℝ) + 1)) = ε := by rw [h_arg_12539]; field_simp
  set M₀ : ℝ := 2 * ((d : ℝ) * |C| + d * N₁) / ε + 1 with h_arg_10768
  have h_le_6903 : 0 ≤ M₀ := by positivity
  let E : Finset Nat.Primes := N₂.primeFactors.subtype Nat.Prime
  have hE : ∀ q : Nat.Primes, (q : ℕ) ∣ N₂ → q ∈ E := fun q hq =>
    Finset.mem_subtype.2 (Nat.mem_primeFactors.2 ⟨q.2, hq, hN₂.ne'⟩)
  have h_loc_18941 : ∀ᶠ i in 𝒮.U, ∑ q ∈ E, Real.log (q : ℕ) ≤ η * 𝒮.J i := by
    show ∀ᶠ i in (V.U : Filter ℕ), ∑ q ∈ E, Real.log (q : ℕ) ≤ η * V.J i
    filter_upwards [V.tendsto.eventually_ge_atTop ((∑ q ∈ E, Real.log (q : ℕ)) / η)] with i hi
    rw [div_le_iff₀ hη] at hi
    linarith
  obtain ⟨e, he, h_loc_23654⟩ := free 𝒮 X Φ (fun _ => E) η hΦ hη h_loc_18941
  let h_loc_13360 : Matrix (Fin X.s) (Fin n) K₁ := fun b l => 𝒯.D b (t l)
  obtain ⟨I₀, hI₀⟩ := exists_nonzero_maximal_minor h_loc_13360 (eq_zero_of_independent_columns hli)
  let M : Matrix (Fin X.s) (Fin n) V.𝔸.L := e.map j * h_loc_13360.map ι₁
  have hM : ∀ g, M *ᵥ g = 0 → g = 0 := by
    intro g hg
    have lie_bracket_eq_zero_of_ne : (e.map j).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (map_ne_zero j).2 he
    have h1 : h_loc_13360.map ι₁ *ᵥ g = 0 :=
      Matrix.eq_zero_of_mulVec_eq_zero lie_bracket_eq_zero_of_ne (by rw [Matrix.mulVec_mulVec]; exact hg)
    refine eq_zero_of_minor_det_ne_zero (I := I₀) ?_ g h1
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero ι₁).2 hI₀
  obtain ⟨I, hI⟩ := exists_nonzero_maximal_minor M hM
  set c : V.𝔸.L := (M.submatrix I id).det with h_arg_3144
  let h_loc_6629 : B → Matrix (Fin n) (Fin n) V.𝔸.L := fun β => M.submatrix I id * (A β).map ι₁
  have h_loc_11491 : ∀ β a k, h_loc_6629 β a k = ∑ b, j (e (I a) b) * ι₁ (𝒯.D b (u β k) / u β k) := by
    intro β a k
    simp only [h_loc_6629, M, h_loc_13360, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.map_apply, id, ((hA β).2 k).2,
      map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have dif_105 : ∀ β, (h_loc_6629 β).det = c * ι₁ (A β).det := fun β => by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    exact Matrix.det_mul _ _
  have h_loc_8967 : ∀ y : X.K, j (X.ι y) = ι₁ (algebraMap X.K K₁ y) := fun y => (RingHom.congr_fun hj₁ y).symm
  have h_loc_22077 : ∀ (φ : X.K) (b' : Fin X.s), j ((e *ᵥ X.derivation_eval_quotient X.D φ) b') =
      ∑ b, j (e b' b) * ι₁ (𝒯.D b (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ) := by
    intro φ b'
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, MonicPolynomialSystem.derivation_eval_quotient, h_loc_8967, map_div₀, hD]
  let h_loc_25027 : Finset K₁ := G₁ ∪ G₂ ∪ (Finset.univ.image fun β => ι₀ (P.der_117 (𝒰.u β))) ∪
    (Finset.univ.image fun p : 𝒰.B × Fin P.n => ι₀ (𝒰.u p.1 p.2)) ∪ (Finset.univ.image fun β => (A β).det) ∪
    (Finset.univ.image fun p : B × Fin n => u p.1 p.2) ∪
    (Finset.univ.image fun p : B × Fin n × Fin X.s => 𝒯.D p.2.2 (u p.1 p.2.1) / u p.1 p.2.1) ∪
    (Φ.image (algebraMap X.K K₁)) ∪
    (Finset.univ.image fun p : Φ × Fin X.s => 𝒯.D p.2 (algebraMap X.K K₁ p.1) / algebraMap X.K K₁ p.1) ∪
    S.image (algebraMap X.K K₁)
  have combine_arithmetic_bounds : ∀ g, (g ∈ G₁ ∨ g ∈ G₂ ∨ g ∈ (Finset.univ.image fun β => ι₀ (P.der_117 (𝒰.u β))) ∨
      g ∈ (Finset.univ.image fun p : 𝒰.B × Fin P.n => ι₀ (𝒰.u p.1 p.2)) ∨
      g ∈ (Finset.univ.image fun β => (A β).det) ∨ g ∈ (Finset.univ.image fun p : B × Fin n => u p.1 p.2) ∨
      g ∈ (Finset.univ.image fun p : B × Fin n × Fin X.s => 𝒯.D p.2.2 (u p.1 p.2.1) / u p.1 p.2.1) ∨
      g ∈ (Φ.image (algebraMap X.K K₁)) ∨
      g ∈ (Finset.univ.image fun p : Φ × Fin X.s => 𝒯.D p.2 (algebraMap X.K K₁ p.1) / algebraMap X.K K₁ p.1) ∨
      g ∈ S.image (algebraMap X.K K₁)) → g ∈ h_loc_25027 := by
    intro g hg
    simp only [h_loc_25027, Finset.mem_union, or_assoc]
    exact hg
  have eigenvalue_valuation_eq_of_integral_left_mul := values V.U V.J V.F V.𝔸
  have h_loc_17081 := values V.U V.J (fun _ => ℚ) h_arg_2351
  have e0 := points V.U V.J V.F V.𝔸 K₁ ι₁ h_loc_25027
  have e2 : ∀ᶠ i in V.U, V.𝔸.val i c ≠ 0 := eigenvalue_valuation_eq_of_integral_left_mul.2.2.2.1 c hI
  have spe_100 : ∀ᶠ i in V.U, ∀ β, V.𝔸.val i (ι₁ (A β).det) ≠ 0 ∧ ∀ k, V.𝔸.val i (ι₁ (u β k)) ≠ 0 :=
    eventually_all.2 fun β => (eigenvalue_valuation_eq_of_integral_left_mul.2.2.2.1 _ ((map_ne_zero ι₁).2 (hA β).1)).and
      (eventually_all.2 fun k => eigenvalue_valuation_eq_of_integral_left_mul.2.2.2.1 _ ((map_ne_zero ι₁).2 ((hA β).2 k).1))
  have finite_prime_condition_of_max_valuation_diff : ∀ᶠ i in V.U, ∀ β, V.𝔸.val i (h_loc_6629 β).det = ((h_loc_6629 β).map (V.𝔸.val i)).det ∧
      V.𝔸.val i (c * ι₁ (A β).det) = V.𝔸.val i c * V.𝔸.val i (ι₁ (A β).det) :=
    eventually_all.2 fun β => (eigenvalue_valuation_eq_of_integral_left_mul.2.2.2.2.2.2.2 (Fin n) (h_loc_6629 β)).and (V.𝔸.val_mul _ _)
  have integral_polynomial_hypothesis_of_aux_conditions : ∀ᶠ i in V.U, ∀ φ : Φ, h_arg_2351.val i (X.ι φ) ≠ 0 ∧
      ((h_arg_2351.val i (X.ι φ) : ℚ) : V.F i) = V.𝔸.val i (ι₁ (algebraMap X.K K₁ φ)) :=
    eventually_all.2 fun φ => (h_loc_17081.2.2.2.1 _ ((map_ne_zero X.ι).2 (hΦ φ φ.2))).and
      ((hj (X.ι φ)).mono fun i hi => by rw [← hi, h_loc_8967])
  have h_loc_14860 : ∀ᶠ i in V.U, ∀ β a k, V.𝔸.val i (h_loc_6629 β a k) =
      ∑ b, V.𝔸.val i (j (e (I a) b)) * V.𝔸.val i (ι₁ (𝒯.D b (u β k) / u β k)) :=
    eventually_all.2 fun β => eventually_all.2 fun a => eventually_all.2 fun k => by
      rw [h_loc_11491]
      exact eventually_val_sum_mul values V.𝔸 (fun b => j (e (I a) b)) fun b => ι₁ (𝒯.D b (u β k) / u β k)
  have differential_control_of_integrality : ∀ᶠ i in V.U, ∀ (φ : Φ) a, ((h_arg_2351.val i ((e *ᵥ X.derivation_eval_quotient X.D (φ : X.K)) (I a)) : ℚ) : V.F i) =
      ∑ b, V.𝔸.val i (j (e (I a) b)) *
        V.𝔸.val i (ι₁ (𝒯.D b (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ)) :=
    eventually_all.2 fun φ => eventually_all.2 fun a => by
      filter_upwards [hj ((e *ᵥ X.derivation_eval_quotient X.D (φ : X.K)) (I a)), eventually_val_sum_mul values V.𝔸
        (fun b => j (e (I a) b)) fun b => ι₁ (𝒯.D b (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ)] with i h1 h2
      rw [← h1, h_loc_22077, h2]
  have field_condition_of_matrix_valuation : ∀ᶠ i in V.U, ∀ c ∈ S, ht (h_arg_2351.val i (X.ι c)) ≤ ε' * V.J i ∧
      ((h_arg_2351.val i (X.ι c) : ℚ) : V.F i) = V.𝔸.val i (ι₁ (algebraMap X.K K₁ c)) :=
    (eventually_all_finset S).2 fun c hc =>
      (((X.mem_iff c).1 (by rw [← hκ]; exact hS c hc)) ε' hε').and
        ((hj (X.ι c)).mono fun i hi => by rw [← hi, h_loc_8967])
  have frame_sub_ne_zero : ∀ᶠ i in V.U, M₀ ≤ V.J i := V.tendsto.eventually_ge_atTop M₀
  obtain ⟨i, ⟨z, hz⟩, ⟨a, b, h_loc_16619⟩, h2, h3, h4, h5, abv_100, h7, h_loc_9582, h_loc_102, hlo_156⟩ :=
    (e0.and (V.fil_101.and (e2.and (spe_100.and (finite_prime_condition_of_max_valuation_diff.and (integral_polynomial_hypothesis_of_aux_conditions.and (h_loc_23654.and (h_loc_14860.and (differential_control_of_integrality.and (field_condition_of_matrix_valuation.and frame_sub_ne_zero)))))))))).exists
  have hG : ∀ g ∈ h_loc_25027, z.val g = V.𝔸.val i (ι₁ g) := fun g hg => (hz g hg).2
  have h_ne_zero_128 : adelic_height (fun β => V.𝔸.val i (V.ι (P.der_117 (𝒰.u β))))
      (fun β k => V.𝔸.val i (V.ι (𝒰.u β k))) a b =
      adelic_height (fun β => z.val (ι₀ (P.der_117 (𝒰.u β)))) (fun β k => z.val (ι₀ (𝒰.u β k))) a b := by
    congr 1
    · funext β
      rw [hG _ (combine_arithmetic_bounds _ (.inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (fun β => ι₀ (P.der_117 (𝒰.u β))) (Finset.mem_univ β))), ← hι,
        RingHom.comp_apply]
    · funext β k
      rw [hG _ (combine_arithmetic_bounds _ (.inr <| .inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (fun p : 𝒰.B × Fin P.n => ι₀ (𝒰.u p.1 p.2)) (Finset.mem_univ (β, k)))), ← hι,
        RingHom.comp_apply]
  obtain ⟨a', b', pairing_sub_left⟩ := hbound (V.F i) z
    (fun g hg => (hz g (combine_arithmetic_bounds g (.inl hg))).1) a b
  have hu : ∀ β k, u β k ∈ h_loc_25027 := fun β k => combine_arithmetic_bounds _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inl <|
    Finset.mem_image_of_mem (fun p : B × Fin n => u p.1 p.2) (Finset.mem_univ (β, k)))
  have hβ : ∀ β, z.val (A β).det ≠ 0 ∧ (∀ k, z.val (u β k) ≠ 0) ∧
      V.𝔸.val i c * z.val (A β).det = ((h_loc_6629 β).map (V.𝔸.val i)).det := fun β => by
    have h_le_1245 : z.val (A β).det = V.𝔸.val i (ι₁ (A β).det) := hG _ (combine_arithmetic_bounds _ (.inr <| .inr <| .inr <| .inr <| .inl <|
      Finset.mem_image_of_mem (fun β => (A β).det) (Finset.mem_univ β)))
    refine ⟨by rw [h_le_1245]; exact (h3 β).1, fun k => by rw [hG _ (hu β k)]; exact (h3 β).2 k, ?_⟩
    rw [h_le_1245, ← (h4 β).2, ← dif_105, (h4 β).1]
  have h_le_873 : ∀ β k, weighted_moment_condition N₂ (z.val (u β k)) (fun a => (h_loc_6629 β).map (V.𝔸.val i) a k)
      (fun φ : Φ => ((h_arg_2351.val i (X.ι φ) : ℚ) : V.F i))
      (fun φ a => ((h_arg_2351.val i ((e *ᵥ X.derivation_eval_quotient X.D (φ : X.K)) (I a)) : ℚ) : V.F i)) := by
    intro β k
    have hx := parabolic_lie_automorphism_exp_of_nilpotent_ad (V.F i) z (fun g hg => (hz g (combine_arithmetic_bounds g (.inr <| .inl hg))).1) (u β k)
      (Finset.mem_image_of_mem (fun p : B × Fin n => u p.1 p.2) (Finset.mem_univ (β, k)))
    have hf : (fun φ : Φ => z.val (algebraMap X.K K₁ φ)) = fun φ : Φ => ((h_arg_2351.val i (X.ι φ) : ℚ) : V.F i) := by
      funext φ
      rw [(h5 φ).2, hG _ (combine_arithmetic_bounds _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (algebraMap X.K K₁) φ.2))]
    rw [hf] at hx
    refine weighted_moment_linear_transform hx (fun a b => V.𝔸.val i (j (e (I a) b))) (fun a => ?_) (fun φ a => ?_)
    · rw [Matrix.map_apply, h7 β a k]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hG _ (combine_arithmetic_bounds _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (fun p : B × Fin n × Fin X.s => 𝒯.D p.2.2 (u p.1 p.2.1) / u p.1 p.2.1)
          (Finset.mem_univ (β, k, b))))]
    · rw [h_loc_9582 φ a]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hG _ (combine_arithmetic_bounds _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (fun p : Φ × Fin X.s => 𝒯.D p.2 (algebraMap X.K K₁ p.1) / algebraMap X.K K₁ p.1)
          (Finset.mem_univ (φ, b))))]
  have hsum := hC (V.F i) B Φ (fun β => z.val (A β).det) (fun β k => z.val (u β k))
    (fun β => (h_loc_6629 β).map (V.𝔸.val i)) (V.𝔸.val i c) (fun φ => h_arg_2351.val i (X.ι φ))
    (fun φ a => h_arg_2351.val i ((e *ᵥ X.derivation_eval_quotient X.D (φ : X.K)) (I a))) E (2 * η * V.J i) (by simp) h2 hβ
    (fun φ => (h5 φ).1) hE (prime_weight_bound_reindex abv_100 I) h_le_873 a' b'
  have h_loc_19600 : ∑ c ∈ S, ht (z.val (algebraMap X.K K₁ c)) ≤ S.card * (ε' * V.J i) := by
    calc ∑ c ∈ S, ht (z.val (algebraMap X.K K₁ c)) ≤ ∑ _c ∈ S, ε' * V.J i := by
          refine Finset.sum_le_sum fun c hc => ?_
          rw [hG _ (combine_arithmetic_bounds _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
            Finset.mem_image_of_mem (algebraMap X.K K₁) hc)), ← (h_loc_102 c hc).2, height_rat_cast]
          exact (h_loc_102 c hc).1
      _ = S.card * (ε' * V.J i) := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [h_ne_zero_128] at h_loc_16619
  rw [V.degree i] at pairing_sub_left hsum
  have h_loc_16021 : 0 ≤ V.J i := h_le_6903.trans hlo_156
  have shifted_commutator_sandwich_eq_zero : (d : ℝ) * (n * (2 * η * V.J i)) ≤ ε / 4 * V.J i := by
    have h := mul_nonneg (mul_nonneg hη.le (by positivity : (0 : ℝ) ≤ d + n + 1)) h_loc_16021
    have h' : η * (8 * ((d : ℝ) + 1) * ((n : ℝ) + 1)) * V.J i = ε * V.J i := by rw [h_le_7698]
    linarith
  have mul_106 : (d : ℝ) * (S.card * (ε' * V.J i)) ≤ ε / 4 * V.J i := by
    have h := mul_nonneg (mul_nonneg hε'.le (by positivity : (0 : ℝ) ≤ d + S.card + 1)) h_loc_16021
    have h' : ε' * (4 * ((d : ℝ) + 1) * ((S.card : ℝ) + 1)) * V.J i = ε * V.J i := by rw [h_loc_12825]
    linarith
  have h_loc_3537 : ε / 2 * M₀ = d * |C| + d * N₁ + ε / 2 := by
    rw [h_arg_10768]
    field_simp
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ε / 2 * M₀ ≤ ε / 2 * V.J i := mul_le_mul_of_nonneg_left hlo_156 (by positivity)
  have h_loc_9808 : (d : ℝ) * C ≤ d * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) (Nat.cast_nonneg d)
  have h_mem_842 := mul_le_mul_of_nonneg_left h_loc_19600 (Nat.cast_nonneg (α := ℝ) d)
  linarith [h_loc_16619, pairing_sub_left, hsum, shifted_commutator_sandwich_eq_zero, mul_106, h_loc_3537, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, h_loc_9808, h_mem_842]

end w_arith.V.weighted_order_bound.Moc_101
