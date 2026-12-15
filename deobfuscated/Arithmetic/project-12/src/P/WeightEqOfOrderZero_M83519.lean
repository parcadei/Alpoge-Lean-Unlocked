import P.CoordinateLeFirstPairMax_M50907

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

theorem weight_eq_of_order_zero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (e : S.Dir)
    {g : F} (h : sum_109 (S.w e g) = 0) : S.w e g = S.wei_121 g := by
  rcases eq_or_ne g 0 with rfl | symmetric_shear_conjugation
  · simp
  · have evr_100 := (S.w e).ne_zero_iff.2 symmetric_shear_conjugation
    have blm_100 := S.wei_121.ne_zero_iff.2 symmetric_shear_conjugation
    exact le_antisymm ((weight_le_of_valuation_le evr_100 blm_100).2 (Or.inr ⟨S.size _ _, by rw [h, S.sum_compl_eq_zero_1]⟩))
      ((weight_le_of_valuation_le blm_100 evr_100).2 (Or.inr ⟨(S.size _ _).symm, by rw [h, S.sum_compl_eq_zero_1]⟩))

theorem prime_power_window : h_arg_14255.Num_100 := by
  rintro K F _ _ _ _ _ D S G period_function_space ⟨d0⟩
  by_contra h
  have reduction_of_canonical_height_hypotheses : ∀ d, ∃ g ∈ G, sum_109 (S.w d g) ≠ 0 := fun d => by_contra fun b =>
    h ⟨d, fun g hg => by_contra fun z => b ⟨g, hg, z⟩⟩
  haveI : Finite S.Dir := Set.finite_univ_iff.1 ((G.finite_toSet.biUnion fun g _ => S.fin g).subset fun d _ => by
    obtain ⟨g, hg, b⟩ := reduction_of_canonical_height_hypotheses d
    exact Set.mem_biUnion hg b)
  haveI := Fintype.ofFinite S.Dir
  have cc : ∀ d (c : K), S.w d (algebraMap K F c) = S.wei_121 (algebraMap K F c) := fun d c => weight_eq_of_order_zero S d (S.const d c)
  have not_countable_image_ball : ∀ f, S.wei_121 f = 1 → S.w d0 f ≠ 1 → ∃ d, 1 < S.w d f := fun f f1 f2 => by_contra fun b => by
    obtain ⟨c, hc⟩ := S.regular f fun d => le_of_not_gt fun z => b ⟨d, z⟩
    have c1 : S.w d0 (algebraMap K F c) = 1 := by
      rw [cc, ← f1]; exact S.wei_121.map_eq_of_sub_lt (by rwa [Valuation.map_sub_swap, f1])
    exact f2 (((S.w d0).map_eq_of_sub_lt ((direction_weight_lt_one_1 S d0 hc).trans_eq c1.symm)).trans c1)
  obtain ⟨r, r1, r2⟩ : ∃ r, S.wei_121 r = 1 ∧ S.w d0 r ≠ 1 := by
    obtain ⟨g, hg, b⟩ := reduction_of_canonical_height_hypotheses d0
    obtain ⟨c, hc⟩ := S.scale g
    have c0 : S.wei_121 (algebraMap K F c) ≠ 0 := hc ▸ S.wei_121.ne_zero_iff.2 fun z => period_function_space (z ▸ hg)
    refine ⟨g / algebraMap K F c, by rw [map_div₀, hc, div_self c0], fun z => b ?_⟩
    rw [map_div₀, div_eq_one_iff_eq ((cc d0 c).trans_ne c0)] at z
    rw [z, S.const]
  obtain ⟨d1, h1⟩ := not_countable_image_ball r r1 r2
  obtain ⟨d2, h2⟩ := not_countable_image_ball r⁻¹ (by rw [map_inv₀, r1, inv_one]) (by rw [map_inv₀]; exact fun z => r2 (inv_eq_one.1 z))
  rw [map_inv₀] at h2
  replace h2 : S.w d2 r ≤ 1 := le_of_not_gt fun z => h2.not_ge (inv_le_one_of_one_le₀ z.le)
  obtain ⟨c, c1, curve_point_vanishing_of_fiber_hypotheses⟩ : ∃ c : S.Dir → K, (∀ d e, S.w e (algebraMap K F (c d)) ≤ 1) ∧
      ∀ d, S.w d r ≤ 1 → S.w d (r - algebraMap K F (c d)) < 1 := by
    have : ∀ d, ∃ c : K, S.wei_121 (algebraMap K F c) ≤ 1 ∧ (S.w d r ≤ 1 → S.w d (r - algebraMap K F c) < 1) := fun d => by
      by_cases b : S.w d r ≤ 1
      · obtain ⟨c, hc⟩ := S.value d r b
        refine ⟨c, ?_, fun _ => hc⟩
        have := (S.w d).map_sub_le b hc.le
        rwa [sub_sub_cancel, cc] at this
      · exact ⟨0, by simp, fun z => (b z).elim⟩
    choose c a1 a2 using this
    exact ⟨c, fun d e => (cc e _).trans_le (a1 d), a2⟩
  obtain ⟨P, lo, hi⟩ : ∃ P, (∀ d, S.w d r ≤ 1 → S.w d P < 1) ∧ ∀ d, 1 < S.w d r → 1 < S.w d P := by
    refine ⟨∏ e, (r - algebraMap K F (c e)), fun d b => ?_, fun d b => ?_⟩ <;>
      rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ d)]
    · exact mul_lt_one_of_lt_of_le (curve_point_vanishing_of_fiber_hypotheses d b) (Finset.prod_le_one' fun e _ => (S.w d).map_sub_le b (c1 e d))
    · have : ∀ e, 1 < S.w d (r - algebraMap K F (c e)) := fun e =>
        b.trans_eq ((S.w d).map_sub_eq_of_lt_left ((c1 e d).trans_lt b)).symm
      exact (this d).trans_le (le_mul_of_one_le_right' (Finset.one_le_prod' fun e _ => (this e).le))
  have lo' : ∀ d, S.w d r ≤ 1 → S.w d (1 + P)⁻¹ = 1 := fun d b => by
    rw [map_inv₀, (S.w d).map_one_add_of_lt (lo d b), inv_one]
  have hi' : ∀ d, 1 < S.w d r → S.w d (1 + P)⁻¹ < 1 := fun d b => by
    rw [map_inv₀, (S.w d).map_add_eq_of_lt_right ((map_one _).trans_lt (hi d b))]
    exact inv_lt_one_of_one_lt₀ (hi d b)
  obtain ⟨k, hk⟩ := S.regular (1 + P)⁻¹ fun d => (le_or_gt (S.w d r) 1).elim (fun b => (lo' d b).le) fun b => (hi' d b).le
  have evr_100 := (S.w d1).map_sub_lt (hi' d1 h1) (direction_weight_lt_one_1 S d1 hk)
  rw [sub_sub_cancel, cc, ← cc d2] at evr_100
  have blm_100 := (S.w d2).map_add_lt (direction_weight_lt_one_1 S d2 hk) evr_100
  rw [sub_add_cancel, lo' d2 h2] at blm_100
  exact blm_100.false

theorem pair_max_eq_coordinate_sup {F : Type} [Field F] {w : Valuation F Γ} {a : Fin 4 → F} {ζ : F} (h_loc_17138 : ζ ^ 8 = -1)
    (not_countable_image_ball : ∀ q, ¬ ExtValProp.e721402 w (ExtValProp.exi_103 a ζ q) < 1) (i j : Fin 4) (h : i ≠ j) : max (w (a i)) (w (a j)) = n746359 w a := by
  have wz : ∀ x, w (ζ * x) = w x := fun x => by
    rw [map_mul, (pow_eq_one_iff_of_nonneg zero_le' (by norm_num : 8 ≠ 0)).1 (show w ζ ^ 8 = 1 by
      rw [← map_pow, h_loc_17138, Valuation.map_neg, map_one]), one_mul]
  have key : ∀ i j, (∀ k, w (a k) ≤ max (w (a i)) (w (a j))) → max (w (a i)) (w (a j)) = n746359 w a ∧
      max (w (a j)) (w (a i)) = n746359 w a := fun i j b => by
    obtain ⟨k, hk⟩ := exists_valuation_eq_sup w a
    have := le_antisymm (max_le (valuation_le_sup w a i) (valuation_le_sup w a j)) (hk ▸ b k)
    exact ⟨this, (max_comm _ _).trans this⟩
  have four : ∀ {P : Fin 4 → Prop}, P 0 → P 1 → P 2 → P 3 → ∀ i, P i := fun a b c d i => by
    fin_cases i
    exacts [a, b, c, d]
  have g := fun q => coordinate_le_first_pair_max (not_countable_image_ball q)
  have h_loc_3087 := key 0 1 (g (0, false))
  have h_le_4899 := key 2 3 (four (g (0, true) 2) (g (0, true) 3) (g (0, true) 0) (g (0, true) 1))
  have h_loc_19479 := key 0 2 (four (g (1, false) 0) (g (1, false) 2) (g (1, false) 1) (g (1, false) 3))
  have h_le_6086 := key 1 3 (four (g (1, true) 2) (g (1, true) 0) (g (1, true) 3) (g (1, true) 1))
  have evr_100 : w (ζ * a 1) ≤ max (w (a 0)) (w (ζ * a 3)) := g (2, false) 3
  have blm_100 : w (a 2) ≤ max (w (a 0)) (w (ζ * a 3)) := g (2, false) 2
  have def_100 : w (a 0) ≤ max (w (a 2)) (w (ζ * a 1)) := g (2, true) 2
  have par_102 : w (ζ * a 3) ≤ max (w (a 2)) (w (ζ * a 1)) := g (2, true) 3
  simp only [wz] at evr_100 blm_100 def_100 par_102
  have h_loc_1206 := key 0 3 (four (le_max_left _ _) evr_100 blm_100 (le_max_right _ _))
  have h_loc_13977 := key 2 1 (four def_100 (le_max_right _ _) (le_max_left _ _) par_102)
  revert i j
  exact four (four (fun h => (h rfl).elim) (fun _ => h_loc_3087.1) (fun _ => h_loc_19479.1) fun _ => h_loc_1206.1)
    (four (fun _ => h_loc_3087.2) (fun h => (h rfl).elim) (fun _ => h_loc_13977.2) fun _ => h_le_6086.1)
    (four (fun _ => h_loc_19479.2) (fun _ => h_loc_13977.1) (fun h => (h rfl).elim) fun _ => h_le_4899.1)
    (four (fun _ => h_loc_1206.2) (fun _ => h_le_6086.2) (fun _ => h_le_4899.2) fun h => (h rfl).elim)

theorem field_norm_condition_of_corrections (p1 : h_arg_14255.scaled_corrections_mem_valuation_subring) (p2 : h_arg_14255.BinaryPolynomial_1) : h_arg_14255.valuation_norm_condition_1 := by
  rintro K F _ _ _ _ _ _ D S a ζ X com_109 h2 hζ hs - hN hd hO hk
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have h_loc_17138 : algebraMap K F ζ ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  rcases eq_or_ne (algebraMap K F com_109) 0 with h_ne_zero_356 | h_ne_zero_356
  · exact ⟨0, rfl, by simp, by simp, fun i j _ _ => by simp [h_ne_zero_356], fun d i j _ _ => by simp [h_ne_zero_356]⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin 4 → F, ∀ i j, la D a i j / algebraMap K F com_109 = θ j - θ i :=
    ⟨fun i => D (a i) / (a i * algebraMap K F com_109), fun i j => by
      have := hs.ne i; have := hs.ne j
      rw [la, exi_101]; field_simp⟩
  have up : ∀ d i, S.w d (a i) = n746359 (S.w d) a → S.wei_121 (a i) = n746359 S.wei_121 a := fun d i h => by
    obtain ⟨k, hk⟩ := exists_valuation_eq_sup S.wei_121 a
    exact le_antisymm (valuation_le_sup _ _ _) (hk ▸ optional_place_transition_le S d (h ▸ valuation_le_sup _ _ _))
  have P := fun d => p1 K F D _ _ a _ X (direction_weight_lt_one_1 S d ae_smul_norm_le_of_kernel_ne_zero) h_loc_17138 hs (hO d)
  have positive_pairings : ∀ d m, S.w d (a m) ≠ n746359 (S.w d) a → ∀ i, i ≠ m → S.w d (a i) = n746359 (S.w d) a := fun d m h i hi => by
    have := pair_max_eq_coordinate_sup h_loc_17138 (P d).1 i m hi
    rcases max_choice (S.w d (a i)) (S.w d (a m)) with b | b
    · exact b.symm.trans this
    · exact (h (b.symm.trans this)).elim
  have le : ∀ d i j, S.w d (a i) = n746359 (S.w d) a → S.w d (a j) = n746359 (S.w d) a → S.w d (θ j - θ i) ≤ 1 :=
    fun d i j hi hj => by
      have b := (P d).2
      rw [← hk, ← weight_eq_of_order_zero S d (S.const d com_109), pow_le_pow_iff_left₀ zero_le' zero_le' two_ne_zero] at b
      rw [← hθ, map_div₀, div_le_one₀ (zero_lt_iff.2 ((S.w d).ne_zero_iff.2 h_ne_zero_356)), la, map_div₀, map_mul, hi, hj,
        ← pow_two]
      refine le_trans ?_ b
      rw [f670928, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (exi_101 D a q.1 q.2))
        (Finset.mem_univ (i, j))) le_rfl
  have reg : ∀ f, (∀ d, S.w d f ≤ 1) → ∃ c : K, ‖c‖ ≤ 1 ∧ S.wei_121 (f - algebraMap K F c) < 1 := fun f h => by
    obtain ⟨c, hc⟩ := S.regular f h
    obtain ⟨d⟩ := hd
    have := S.wei_121.map_sub_le ((optional_place_transition_le S (h := 1) d ((h d).trans (map_one _).ge)).trans (map_one _).le) hc.le
    rw [sub_sub_cancel] at this
    exact ⟨c, by simpa using (hN c 1).1 (by simpa using this), hc⟩
  have fin : ∀ (b : Fin 4) (x y : K), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → (∀ i, S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (θ i - θ b - algebraMap K F (![x + y, x, y, 0] i - ![x + y, x, y, 0] b)) < 1) →
      ∃ exists_rational_intertwiner_of_weight_vanishing : Fin 4 → K, exists_rational_intertwiner_of_weight_vanishing 3 = 0 ∧ exists_rational_intertwiner_of_weight_vanishing 0 = exists_rational_intertwiner_of_weight_vanishing 1 + exists_rational_intertwiner_of_weight_vanishing 2 ∧ (∀ i, ‖exists_rational_intertwiner_of_weight_vanishing i‖ ≤ 1) ∧ derivation_quadruple_valuation_condition D a com_109 exists_rational_intertwiner_of_weight_vanishing S.wei_121 ∧
        ∀ d, derivation_quadruple_valuation_condition D a com_109 exists_rational_intertwiner_of_weight_vanishing (S.w d) := fun b x y hx hy h => by
    have s0 : derivation_quadruple_valuation_condition D a com_109 ![x + y, x, y, 0] S.wei_121 := fun i j hi hj => by
      rw [hθ]
      convert S.wei_121.map_sub_lt (h j hj) (h i hi) using 2
      simp only [map_sub]; ring
    refine ⟨_, rfl, rfl, fun i => ?_, s0, fun d i j hi hj => direction_weight_lt_one_1 S d (s0 i j (up d i hi) (up d j hj))⟩
    fin_cases i
    exacts [(IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy), hx, hy, norm_zero.trans_le zero_le_one]
  have norm_sub_le_of_ultrametric : ∀ {x y : K}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x - y‖ ≤ 1 := fun hx hy => by
    rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))
  have weierstrass_invariants_and_torsion_mem : ∀ m, S.wei_121 (a m) ≠ n746359 S.wei_121 a → ∀ i j, i ≠ m → j ≠ m →
      ∃ c : K, ‖c‖ ≤ 1 ∧ S.wei_121 (θ j - θ i - algebraMap K F c) < 1 := fun m h i j hi hj =>
    reg _ fun d => le d i j (positive_pairings d m (fun z => h (up d m z)) i hi) (positive_pairings d m (fun z => h (up d m z)) j hj)
  have four : ∀ {P : Fin 4 → Prop}, P 0 → P 1 → P 2 → P 3 → ∀ i, P i := fun a b c d i => by
    fin_cases i
    exacts [a, b, c, d]
  by_cases h0 : S.wei_121 (a 0) = n746359 S.wei_121 a
  swap
  · obtain ⟨x, hx, e1⟩ := weierstrass_invariants_and_torsion_mem 0 h0 3 1 (by decide) (by decide)
    obtain ⟨y, hy, e2⟩ := weierstrass_invariants_and_torsion_mem 0 h0 3 2 (by decide) (by decide)
    exact fin 3 x y hx hy (four (fun z => (h0 z).elim) (fun _ => by simpa using e1) (fun _ => by simpa using e2)
      fun _ => by simp)
  by_cases h1 : S.wei_121 (a 1) = n746359 S.wei_121 a
  swap
  · obtain ⟨x, hx, e1⟩ := weierstrass_invariants_and_torsion_mem 1 h1 3 0 (by decide) (by decide)
    obtain ⟨y, hy, e2⟩ := weierstrass_invariants_and_torsion_mem 1 h1 3 2 (by decide) (by decide)
    exact fin 3 (x - y) y (norm_sub_le_of_ultrametric hx hy) hy (four (fun _ => by simpa using e1) (fun z => (h1 z).elim)
      (fun _ => by simpa using e2) fun _ => by simp)
  by_cases h2' : S.wei_121 (a 2) = n746359 S.wei_121 a
  swap
  · obtain ⟨x, hx, e1⟩ := weierstrass_invariants_and_torsion_mem 2 h2' 3 0 (by decide) (by decide)
    obtain ⟨y, hy, e2⟩ := weierstrass_invariants_and_torsion_mem 2 h2' 3 1 (by decide) (by decide)
    exact fin 3 y (x - y) hy (norm_sub_le_of_ultrametric hx hy) (four (fun _ => by simpa using e1) (fun _ => by simpa using e2)
      (fun z => (h2' z).elim) fun _ => by simp)
  by_cases h3 : S.wei_121 (a 3) = n746359 S.wei_121 a
  swap
  · obtain ⟨x, hx, e1⟩ := weierstrass_invariants_and_torsion_mem 3 h3 0 2 (by decide) (by decide)
    obtain ⟨y, hy, e2⟩ := weierstrass_invariants_and_torsion_mem 3 h3 0 1 (by decide) (by decide)
    refine fin 0 (-x) (-y) (by rwa [norm_neg]) (by rwa [norm_neg]) (four (fun _ => by simp) (fun _ => ?_) (fun _ => ?_)
      fun z => (h3 z).elim)
    · exact (congrArg (fun c => S.wei_121 (θ 1 - θ 0 - algebraMap K F c)) (show -x - (-x + -y) = y by ring)).trans_lt e2
    · exact (congrArg (fun c => S.wei_121 (θ 2 - θ 0 - algebraMap K F c)) (show -y - (-x + -y) = x by ring)).trans_lt e1
  have ga : S.wei_121 (θ 1 - θ 0 + (θ 3 - θ 2)) < 1 := by
    obtain ⟨e, he⟩ := prime_power_window K F D S (Finset.univ.image a) (by simpa using hs.ne) hd
    have al : ∀ i, S.w e (a i) = n746359 (S.w e) a := fun i => by
      obtain ⟨k, hk⟩ := exists_valuation_eq_sup (S.w e) a
      rw [← hk, weight_eq_of_order_zero S e (he (a i) (by simp)), weight_eq_of_order_zero S e (he (a k) (by simp)),
        four (P := fun i => S.wei_121 (a i) = n746359 S.wei_121 a) h0 h1 h2' h3 i,
        four (P := fun i => S.wei_121 (a i) = n746359 S.wei_121 a) h0 h1 h2' h3 k]
    have b := (p2 K F D _ _ a _ X (direction_weight_lt_one_1 S e ae_smul_norm_le_of_kernel_ne_zero) h_loc_17138 hs (hO e) al).2.2
    rw [← hk, ← weight_eq_of_order_zero S e (S.const e com_109), ← map_pow, ← map_mul] at b
    replace b := optional_place_transition_le S e b
    have q := zero_lt_iff.2 (S.wei_121.ne_zero_iff.2 (pow_ne_zero 2 h_ne_zero_356))
    rw [map_mul, ← div_le_iff₀ q, ← map_div₀, ← div_pow, add_div, hθ, hθ, map_pow] at b
    exact (pow_lt_one_iff_of_nonneg zero_le' two_ne_zero).1 (b.trans_lt ae_smul_norm_le_of_kernel_ne_zero)
  have both : ∀ d, S.w d (θ 1 - θ 3) ≤ 1 ∧ S.w d (θ 2 - θ 3) ≤ 1 := fun d => by
    have g := (direction_weight_lt_one_1 S d ga).le
    have h_le_4294 : S.w d (θ 1 - θ 0) ≤ 1 → S.w d (θ 2 - θ 3) ≤ 1 := fun z =>
      (congrArg (S.w d) (by ring)).trans_le ((S.w d).map_sub_le z g)
    by_cases def_100 : S.w d (a 3) = n746359 (S.w d) a
    swap
    · have o := positive_pairings d 3 def_100
      have := h_le_4294 (le d 0 1 (o 0 (by decide)) (o 1 (by decide)))
      exact ⟨(congrArg (S.w d) (by ring)).trans_le
        ((S.w d).map_add_le (le d 2 1 (o 2 (by decide)) (o 1 (by decide))) this), this⟩
    by_cases blm_100 : S.w d (a 2) = n746359 (S.w d) a
    swap
    · have o := positive_pairings d 2 blm_100
      exact ⟨le d 3 1 def_100 (o 1 (by decide)), h_le_4294 (le d 0 1 (o 0 (by decide)) (o 1 (by decide)))⟩
    refine ⟨?_, le d 3 2 def_100 blm_100⟩
    by_cases evr_100 : S.w d (a 1) = n746359 (S.w d) a
    · exact le d 3 1 def_100 evr_100
    · exact (congrArg (S.w d) (by ring)).trans_le ((S.w d).map_add_le
        ((S.w d).map_add_le g (le d 3 0 def_100 (positive_pairings d 1 evr_100 0 (by decide)))) (le d 3 2 def_100 blm_100))
  obtain ⟨x, hx, e1⟩ := reg _ fun d => (both d).1
  obtain ⟨y, hy, e2⟩ := reg _ fun d => (both d).2
  refine fin 3 x y hx hy (four (fun _ => ?_) (fun _ => by simpa using e1) (fun _ => by simpa using e2) fun _ => by simp)
  have mixed_anticommutator_eq_scaled_delta : S.wei_121 (algebraMap K F y) ≤ 1 := by simpa using (hN y 1).2 (by simpa using hy)
  refine (congrArg S.wei_121 ?_).trans_lt (S.wei_121.map_sub_lt (S.wei_121.map_sub_lt (S.wei_121.map_sub_lt e1 e2) ga) (valuation_mul_lt_one_of_le_of_lt_1 ae_smul_norm_le_of_kernel_ne_zero mixed_anticommutator_eq_scaled_delta))
  show θ 0 - θ 3 - algebraMap K F (x + y - 0) = _
  rw [sub_zero, map_add]; ring

end w_arith.ValueGroupArithmetic
