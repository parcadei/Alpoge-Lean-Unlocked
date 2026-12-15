module
public import P.MvPolynomialReductionCondition_M00728
public import P.CoordinateMemAdjoinCoordinates_M97080
public import P.PrimeSubfieldEstimate_M36849
public import P.HeightMulLe_M44237
public import P.Jump_M35996
public import P.ResidueCongrMul_M76217

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.MatrixImplicationChain
open AbcStatement_1 Module MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.weighted_order_bound w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion w_arith.V.bombieri_lang_height_hypothesis
open w_arith.V.weighted_order_bound.chart_gluing_field_extension_condition.FiniteIndexData
open Fintype (card)

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) (hg : g ≤ g') :
    Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : Alg_102 g y x)
    (hg : g ≤ g') : Alg_102 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := h
  exact ⟨H, h0, effective_form_bound_mono hb hg, he⟩

private theorem quot_of_size_mono {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ} (h : Quo_100 g w x)
    (hg : g ≤ g') : Quo_100 g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := h
  exact ⟨a, b, effective_form_bound_mono ha hg, effective_form_bound_mono hb hg, h0, he⟩

private theorem exceptional_map_iff {σ A K : Type} [CommRing A] [CommRing K] (f : A →+* K)
    (hf : Function.Injective f) (e : ℕ) (t : σ → A) : Exceptional_1 e (fun i => f (t i)) ↔ Exceptional_1 e t := by
  have key : ∀ H : MvPolynomial σ ℤ, aeval (fun i => f (t i)) H = f (aeval t H) := fun H => by
    induction H using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp]
  constructor
  · rintro ⟨H, h0, hb, he⟩
    exact ⟨H, h0, hb, hf (by rw [← key, he, map_zero])⟩
  · rintro ⟨H, h0, hb, he⟩
    exact ⟨H, h0, hb, by rw [key, he, map_zero]⟩

private theorem algebraic_size_invariant_under_equivalence {τ A K : Type} [CommRing A] [CommRing K] (f : A →+* K)
    (hf : Function.Injective f) (g : ℕ) (y : τ → A) (x : A) :
    Alg_102 g (fun i => f (y i)) (f x) ↔ Alg_102 g y x := by
  unfold Alg_102
  rw [← exceptional_map_iff f hf]
  have : (fun o : Option τ => o.elim (f x) fun i => f (y i)) = fun o => f (o.elim x y) := by
    funext o; cases o <;> rfl
  rw [this]

private theorem algebraic_independent_sum_tower {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K) {ι ι' : Type} {u : ι → K}
    {v : ι' → K} (hu : AlgebraicIndependent ℚ u) (h_loc_19037 : ∀ i, u i ∈ κ) (wed_100 : AlgebraicIndependent κ v) :
    AlgebraicIndependent ℚ (Sum.elim u v) := by
  have h := hu.sumElim_of_tower (S := κ) (y := v) (by rintro _ ⟨i, rfl⟩; exact ⟨⟨u i, h_loc_19037 i⟩, rfl⟩) wed_100
  have h' := h.comp (Equiv.sumComm ι ι') (Equiv.injective _)
  convert h' using 1
  funext i
  cases i <;> rfl

private def restrict_field_point {K : Type} [Field K] [CharZero K] (A : IntermediateField ℚ K) (z : FieldValuedPoint K ℚ) : FieldValuedPoint A ℚ where
  A := z.A.comap (A.val : A →+* K)
  φ := z.φ.comp (((A.val : A →+* K).comp (z.A.comap (A.val : A →+* K)).subtype).codRestrict z.A fun x => x.2)

private theorem restrict_field_point_val {K : Type} [Field K] [CharZero K] (A : IntermediateField ℚ K) (z : FieldValuedPoint K ℚ) (x : A) :
    (restrict_field_point A z).val x = z.val x := by
  classical
  unfold FieldValuedPoint.val
  by_cases h : (x : K) ∈ z.A
  · have h' : x ∈ (restrict_field_point A z).A := h
    simp only [h, h', ↓reduceDIte]
    rfl
  · have h' : x ∉ (restrict_field_point A z).A := h
    simp only [h, h', ↓reduceDIte]

private theorem finite_rational_nonunit_places (finite_place_sum_bound : intermediate_field_iteration_condition) {x : ℚ} (hx : x ≠ 0) :
    {q : Nat.Primes | rational_place_norm (some q) x ≠ 1}.Finite := by
  obtain ⟨e, he⟩ := finite_place_sum_bound
  have h : (Function.mulSupport fun w : NumberField.FinitePlace ℚ => w x).Finite :=
    NumberField.FinitePlace.hasFiniteMulSupport hx
  have h_loc_4613 : {q : Nat.Primes | rational_place_norm (some q) x ≠ 1} =
      e.symm ⁻¹' Function.mulSupport fun w : NumberField.FinitePlace ℚ => w x := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.mem_mulSupport, (he (e.symm q)).2 x,
      Equiv.apply_symm_apply]
  rw [h_loc_4613]
  exact h.preimage e.symm.injective.injOn

private theorem polynomial_size_bounds_mono_2 {X : AnalyticLocalSection} {g g' : ℕ} (h : X.Pol_100 g) (hg : g ≤ g') : X.Pol_100 g' :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => alg_111 (h.size.1 j) hg,
    fun l => alg_111 (h.size.2.1 l) hg, fun i => alg_111 (h.size.2.2 i) hg⟩

private theorem arithmetic_tuple_bound_mono {σ : Type} {e e' : ℕ} {r r' : ℝ} {t : σ → ℚ} (h : bounded_field_coordinates e r t) (he : e ≤ e')
    (hr : r ≤ r') : bounded_field_coordinates e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

private theorem ranked_residue_coordinate {G : ℕ → ℕ} (hG : Num_100 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans ((polynomial_presentation_property G hG).2.2.2.1 i j b b hij le_rfl)

private theorem alg_of_size_add {G : ℕ → ℕ} (hG : Num_100 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b :=
  ((polynomial_presentation_property G hG).2.2.2.2.1 i b x y hx hy).1

private theorem alg_of_size_mul_1 {G : ℕ → ℕ} (hG : Num_100 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x * y ≤ G^[i + 1] b :=
  ((polynomial_presentation_property G hG).2.2.2.2.1 i b x y hx hy).2.1

private theorem pow_le_iterate_succ {G : ℕ → ℕ} (hG : Num_100 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x ^ y ≤ G^[i + 1] b :=
  ((polynomial_presentation_property G hG).2.2.2.2.1 i b x y hx hy).2.2.1

private theorem iterated_growth_comparison {G G' : ℕ → ℕ} (h_loc_17611 : wronskian_product_bounds_transfer) (hV : w_arith.V.EffectiveHeightBounds.ded_100 G) (hL : Lift G G')
    {X : AnalyticLocalSection} {g : ℕ} {J : ℝ} (hd : X.Wro_100 G' g J) {k directional_data_of_sequence : ℕ} (hk : k ≤ 95) (hg : g ≤ directional_data_of_sequence)
    (h_loc_23712 : directional_data_of_sequence ≤ G^[k] g) : X.ArithmeticScaleConditions directional_data_of_sequence (G directional_data_of_sequence) J := by
  have hG := hL.1
  have h_loc_12207 := polynomial_presentation_property G hG
  have hd' : X.Wro_100 G (G directional_data_of_sequence) J := by
    refine h_loc_17611 G G' X g (G directional_data_of_sequence) (k + 1) J hG ?_ ?_ ?_ hd
    · exact hg.trans (h_loc_12207.1 directional_data_of_sequence).le
    · rw [Function.iterate_succ_apply']
      exact hG.1 h_loc_23712
    · intro b _
      exact (h_loc_12207.2.2.2.1 (k + 1 + 3) 99 b b (by omega) le_rfl).trans (hL.2 b)
  obtain ⟨-, -, h_loc_11949, hgen⟩ := (hV X (G directional_data_of_sequence) J).1 hd'
  obtain ⟨hsize, h_le_641, -⟩ := hd
  have blo_104 : 0 ≤ J := le_trans (Nat.cast_nonneg _) h_loc_11949.1
  refine ⟨polynomial_size_bounds_mono_2 hsize hg, ⟨fun l => ?_, fun i => ?_⟩, h_loc_11949, hgen⟩
  · exact (h_le_641.1 l).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hg) blo_104)
  · exact (h_le_641.2 i).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hg) blo_104)

private theorem option_sum_reindex_1 (m s : ℕ) : Function.Injective
    (fun o : Option (Fin m ⊕ Fin s) => o.elim (Sum.inl none) (Sum.elim (fun i => Sum.inl (some i)) Sum.inr) :
      Option (Fin m ⊕ Fin s) → Option (Fin m) ⊕ Fin s) := by
  rintro (_ | (i | i)) (_ | (i' | i')) h <;> simp_all

private theorem weighted_parameter_product_bound {a S M J p g₂ γ : ℝ} (ha : 0 ≤ a) (hp1 : 1 ≤ p) (h_loc_16021 : 0 ≤ J)
    (log_size_le : 3 * p * p * a ≤ M) (h_loc_6712 : 3 * p * a ≤ g₂) (h_loc_17005 : 0 < g₂) (hSM : S * M ≤ γ * J) (hγ : γ ≤ p)
    (h_lt_1269 : 0 < M) (h_loc_9014 : M ≤ J) : a * (1 + 1 / g₂ * J + S) ≤ J / p := by
  have hp : 0 < p := by linarith
  have t1 : a * p * 3 ≤ J := by nlinarith [mul_nonneg ha hp.le]
  have t2 : a * (1 / g₂ * J) * p * 3 ≤ J := by
    have e : a * (1 / g₂ * J) * p * 3 = (3 * p * a) / g₂ * J := by field_simp
    rw [e]
    exact mul_le_of_le_one_left h_loc_16021 ((div_le_one h_loc_17005).2 h_loc_6712)
  have matrix_submodule_bound_combined : a * S * p * 3 ≤ J := by
    have shifted_commutator_sandwich_eq_zero : 3 * a * p * (S * M) ≤ 3 * a * p * (γ * J) :=
      mul_le_mul_of_nonneg_left hSM (by positivity)
    have mul_106 : 3 * a * p * (γ * J) ≤ 3 * a * p * (p * J) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hγ h_loc_16021) (by positivity)
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : 3 * a * p * (p * J) ≤ M * J := by nlinarith
    have : a * S * p * 3 * M ≤ J * M := by nlinarith
    exact le_of_mul_le_mul_right this h_lt_1269
  rw [le_div_iff₀ hp]
  nlinarith

theorem polynomial_independence_result : polynomial_extension_of_lift := by
  intro h_loc_17611 hDE h_le_487 h_loc_18133 G G' hL hS hV hC h_inj_100 h_loc_8218 X b g t D J τ hle_126 hind h_arg_13594 hD hτ
  classical
  have hG : Num_100 G := hL.1
  have h_loc_12207 := polynomial_presentation_property G hG
  obtain ⟨hsize, h_le_641, g', hg', h_loc_11949, h_loc_9104⟩ := id hle_126
  have h_loc_16021 : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) h_loc_11949.1
  have h_ne_zero_179 : ∀ w k, τ w k ≠ 0 := by
    intro w k h
    apply (hτ w).1
    unfold der_108
    exact Matrix.det_eq_zero_of_column_eq_zero k fun a => by simp [h]
  rcases Nat.eq_zero_or_pos b with rfl | analytic_polynomial_condition_of_special_linear
  · have h0 : ∀ w, place_contribution X D (τ w) w = 0 := by
      intro w
      have h1 : der_108 D (τ w) = 1 := by
        unfold der_108
        exact Matrix.det_isEmpty
      cases w <;> simp [place_contribution, h1, w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.val_100, rational_place_norm]
    simp only [h0]
    refine ⟨by simp, ?_⟩
    rw [finsum_zero]
    positivity
  have nor_101 : X.m + X.s + card X.γ + card X.ι + X.s ≤ g := by simpa [Fintype.card_sum] using hsize.card_le
  have hbs : b ≤ X.s := by
    have h1 := hind.cardinalMk_le_trdeg
    rw [← X.basis.cardinalMk_eq_trdeg] at h1
    simpa using h1
  have hgg' : g ≤ g' := hg'
  let inverse_matrix_relations : FinitelyIndexedField := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hsize.indep }
  have h_mem_738 : ∀ k, X.c k ∈ X.κ := fun k => by
    rw [hsize.base]
    exact IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩
  let intermediate_field_data_2 : Fin X.m ⊕ Fin b → X.K := Sum.elim (X.c ∘ X.j) t
  have hlo_123 : AlgebraicIndependent ℚ intermediate_field_data_2 :=
    algebraic_independent_sum_tower X.κ (by exact hsize.indep.comp Sum.inl Sum.inl_injective) (fun i => h_mem_738 _) hind
  let decode_assignment : FinitelyIndexedField := { K := X.K, τ := Fin X.m ⊕ Fin b, y := intermediate_field_data_2, indep := hlo_123 }
  have h_loc_19897 : ∀ x : X.K, Alg_102 g X.y x → inverse_matrix_relations.Inv_100 g (fun o : Option (Fin X.m ⊕ Fin b) => o.elim x intermediate_field_data_2) := by
    intro x hx
    refine ⟨?_, ?_, ?_⟩
    · show card (Fin X.m ⊕ Fin X.s) ≤ g
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    · simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
      omega
    · rintro (_ | (i | i))
      · exact hx
      · exact hsize.size.1 _
      · exact h_arg_13594 i
  have h_le_8713 : ∀ k, Alg_102 (G g) intermediate_field_data_2 (X.c k) := by
    intro k
    apply hS.2.2.1 inverse_matrix_relations g (Option (Fin X.m ⊕ Fin b)) _ (h_loc_19897 _ (hsize.size.1 k))
    intro hz
    have hu : AlgebraicIndependent ℚ (fun o : Option (Fin X.m) => o.elim (X.c k) (X.c ∘ X.j)) := by
      have := hz.comp (fun o : Option (Fin X.m) => o.map Sum.inl) (Option.map_injective Sum.inl_injective)
      convert this using 1
      funext o
      cases o <;> rfl
    have szp_100 := algebraic_independent_sum_tower X.κ hu (by rintro (_ | i) <;> exact h_mem_738 _) X.basis.1
    obtain ⟨H, h0, -, he⟩ := hsize.size.1 k
    have h_mem_2285 := szp_100.comp _ (option_sum_reindex_1 X.m X.s)
    have hcomp : (Sum.elim (fun o : Option (Fin X.m) => o.elim (X.c k) (X.c ∘ X.j)) X.T) ∘
        (fun o : Option (Fin X.m ⊕ Fin X.s) => o.elim (Sum.inl none) (Sum.elim (fun i => Sum.inl (some i)) Sum.inr)) =
        fun o : Option (Fin X.m ⊕ Fin X.s) => o.elim (X.c k) X.y := by
      funext o
      rcases o with _ | (i | i) <;> rfl
    rw [hcomp] at h_mem_2285
    have int_109 : AlgebraicIndependent ℤ (fun o : Option (Fin X.m ⊕ Fin X.s) => o.elim (X.c k) X.y) :=
      h_mem_2285.restrictScalars (R := ℤ) (by exact Int.cast_injective)
    exact h0 ((algebraicIndependent_iff.1 int_109) H he)
  have backward_orbit_weight_2 : ∀ k, Alg_102 (G g) intermediate_field_data_2 (t k) := by
    intro k
    apply hS.2.2.1 inverse_matrix_relations g (Option (Fin X.m ⊕ Fin b)) _ (h_loc_19897 _ (h_arg_13594 k))
    intro hz
    exact absurd (hz.injective (a₁ := none) (a₂ := some (Sum.inr k)) rfl) (by simp)

  have h_loc_23224 : gen (Sum.elim X.c t) = adjoin_coordinates X.κ t := by
    unfold gen adjoin_coordinates
    rw [Set.Sum.elim_range, IntermediateField.adjoin_union, hsize.base]
  have h_loc_576 : ∀ x : X.K, x ∈ adjoin_coordinates X.κ t → Alg_102 g X.y x → Alg_102 (G (G g)) intermediate_field_data_2 x := by
    intro x hxA hx
    have hq := hS.2.2.2.2.1 inverse_matrix_relations g (X.γ ⊕ Fin b) (Sum.elim X.c t) x
      ⟨by show card (Fin X.m ⊕ Fin X.s) ≤ g; simp only [Fintype.card_sum, Fintype.card_fin]; omega,
        by simp only [Fintype.card_sum, Fintype.card_fin]; omega,
        by rintro (k | k); exacts [hsize.size.1 k, h_arg_13594 k]⟩ hx (h_loc_23224 ▸ hxA)
    exact (hS.2.1 decode_assignment (G g) (X.γ ⊕ Fin b)).1 (Sum.elim X.c t) x
      (by rintro (k | k); exacts [h_le_8713 k, backward_orbit_weight_2 k]) hq
  let A := adjoin_coordinates X.κ t
  have : CharZero A := (A.val : A →+* X.K).charZero
  let κ' := X.κ.comap A.val
  let t' : Fin b → A := fun k => ⟨t k, coordinate_mem_adjoin_coordinates X.κ t k⟩
  have htop : IntermediateField.adjoin κ' (Set.range t') = ⊤ := adjoin_coordinate_range_eq_top X.κ t
  have h_inj_21 : AlgebraicIndependent κ' t' := coordinate_family_in_adjoin X.κ t hind
  have halg : Algebra.IsAlgebraic (Algebra.adjoin κ' (Set.range t')) A := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  have hbasis : IsTranscendenceBasis κ' t' := (h_inj_21.isTranscendenceBasis_iff_isAlgebraic).2 halg
  obtain ⟨D', h_loc_9241, h_loc_16134⟩ := hDE A κ' b t' hbasis
  have hres : ∀ a (x : A), ((D' a x : A) : X.K) = D a (x : X.K) :=
    h_le_487 A X.K (A.val : A →+* X.K) κ' X.κ b t' D' D hbasis (fun _ hx => hx) ⟨h_loc_9241, h_loc_16134⟩ hD
  have exh_100 : ∀ u : Fin b → A, ((der_108 D' u : A) : X.K) = der_108 D fun k => (u k : X.K) := by
    intro u
    unfold der_108
    rw [show ((Matrix.det (Matrix.of fun a i => D' a (u i) / u i) : A) : X.K) =
      (A.val : A →+* X.K) (Matrix.det (Matrix.of fun a i => D' a (u i) / u i)) from rfl, RingHom.map_det]
    congr 1
    ext a i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀]
    exact congrArg₂ (· / ·) (hres a (u i)) rfl
  have h_mem_2208 : ∀ {ι : Type} (u : ι → A) (x : A), x ∈ gen u ↔ (x : X.K) ∈ gen (fun i => (u i : X.K)) := by
    intro ι u x
    have is_unit_of_matrix_base_change : (gen u).map A.val = gen (fun i => (u i : X.K)) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    rw [← is_unit_of_matrix_base_change, IntermediateField.mem_map]
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      rwa [← Subtype.ext hyx]
  let c' : X.γ → A := fun k => ⟨X.c k, (le_sup_left : X.κ ≤ A) (h_mem_738 k)⟩
  have hbase : κ' = gen c' := by
    ext x
    rw [h_mem_2208]
    change (x : X.K) ∈ X.κ ↔ _
    rw [hsize.base]
  let Y : FieldWithFinitelyGeneratedSubfield :=
    { K := A, κ := κ'
      local_field_condition_5 := ⟨Finset.univ.image c', by rw [hbase, Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
      fg := ⟨Finset.univ.image t', by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, htop]⟩
      s := b, T := t', basis := hbasis, D := D', vertical := h_loc_9241, dual := h_loc_16134 }
  let y' : Fin X.m ⊕ Fin b → A := Sum.elim (c' ∘ X.j) t'
  have log_height_le_of_size_bound : ∀ n (x : A), Alg_102 n y' x ↔ Alg_102 n intermediate_field_data_2 (x : X.K) := by
    intro n x
    rw [← algebraic_size_invariant_under_equivalence (A.val : A →+* X.K) (A.val : A →+* X.K).injective n y' x]
    have hy : (fun i => (A.val : A →+* X.K) (y' i)) = intermediate_field_data_2 := by
      funext i
      rcases i with i | i <;> rfl
    rw [hy]
    rfl
  have coefficient_norm_4 : g ≤ G g := (h_loc_12207.1 g).le
  have h2g : g + g ≤ G^[2] g := ranked_residue_coordinate hG (alg_of_size_add hG (i := 0) le_rfl le_rfl) (by norm_num)
  have h_le_5651 : G g ≤ G^[2] g := ranked_residue_coordinate hG (i := 1) le_rfl (by norm_num)
  have h_loc_12970 : Sized_1 (G^[2] g) Y y' c' t' :=
    { indep := by
        apply AlgebraicIndependent.of_comp A.val
        convert hlo_123 using 1
        funext i
        rcases i with i | i <;> rfl
      base := hbase
      top := by
        refine eq_top_iff.2 fun x _ => (h_mem_2208 _ x).2 ?_
        have h1 : (fun i => ((Sum.elim c' t' i : A) : X.K)) = Sum.elim X.c t := by
          funext i
          rcases i with i | i <;> rfl
        rw [h1, h_loc_23224]
        exact x.2
      card_le := by
        show card (Fin X.m ⊕ Fin b) + card X.γ + card (Fin b) + b ≤ G^[2] g
        simp only [Fintype.card_sum, Fintype.card_fin]
        omega
      size := ⟨fun k => (log_height_le_of_size_bound _ _).2 (alg_111 (h_le_8713 k) h_le_5651),
        fun l => (log_height_le_of_size_bound _ _).2 (alg_111 (backward_orbit_weight_2 l) h_le_5651), fun i => (log_height_le_of_size_bound _ _).2 (alg_111 (backward_orbit_weight_2 i) h_le_5651)⟩ }

  have hg3 : g ≤ G^[3] g := ranked_residue_coordinate hG (i := 0) le_rfl (by norm_num)
  have h_le_4488 : g ≤ G^[4] g := ranked_residue_coordinate hG (i := 0) le_rfl (by norm_num)
  have h_le_7145 : G g ≤ G^[3] g := ranked_residue_coordinate hG (i := 1) le_rfl (by norm_num)
  have hlo_120 : ∀ x : A, Alg_102 (G^[3] g) intermediate_field_data_2 (x : X.K) → Alg_102 (G^[5] g) X.y (x : X.K) := by
    intro x hx
    have hq := hS.2.2.2.2.1 decode_assignment (G^[3] g) (X.γ ⊕ Fin b) (Sum.elim X.c t) (x : X.K)
      ⟨by show card (Fin X.m ⊕ Fin b) ≤ G^[3] g; simp only [Fintype.card_sum, Fintype.card_fin]; omega,
        by simp only [Fintype.card_sum, Fintype.card_fin]; omega,
        by rintro (k | k); exacts [alg_111 (h_le_8713 k) h_le_7145, alg_111 (backward_orbit_weight_2 k) h_le_7145]⟩ hx
        (by rw [h_loc_23224]; exact x.2)
    exact (hS.2.1 inverse_matrix_relations (G^[4] g) (X.γ ⊕ Fin b)).1 (Sum.elim X.c t) (x : X.K)
      (by rintro (k | k); exacts [alg_111 (hsize.size.1 k) h_le_4488, alg_111 (h_arg_13594 k) h_le_4488]) hq
  let differential_growth_estimate := Set.range τ
  have h_finite_95 := hC inverse_matrix_relations g (by show card (Fin X.m ⊕ Fin X.s) ≤ g; simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  have h_finite_41 : differential_growth_estimate.Finite := by
    refine (Set.Finite.pi (t := fun _ : Fin b => {f | Alg_102 g inverse_matrix_relations.y f}) fun _ => h_finite_95.1).subset ?_
    rintro _ ⟨w, rfl⟩ k -
    exact ((hτ w).2 k).2
  have : Fintype differential_growth_estimate := h_finite_41.fintype
  have h_loc_9729 : card differential_growth_estimate ≤ G^[2] g := by
    have : Finite {f | Alg_102 g inverse_matrix_relations.y f} := h_finite_95.1.to_subtype
    have h1 : Nat.card differential_growth_estimate ≤ Nat.card (Fin b → {f | Alg_102 g inverse_matrix_relations.y f}) := by
      refine Nat.card_le_card_of_injective (fun β k => ⟨β.1 k, ?_⟩) ?_
      · obtain ⟨w, hw⟩ := β.2
        rw [← hw]
        exact ((hτ w).2 k).2
      · intro β β' h
        apply Subtype.ext
        funext k
        exact congrArg Subtype.val (congrFun h k)
    have e1 : Nat.card (Fin b → {f | Alg_102 g inverse_matrix_relations.y f}) = {f | Alg_102 g inverse_matrix_relations.y f}.ncard ^ b := by
      rw [Nat.card_fun, Nat.card_coe_set_eq]
      simp
    have e2 : Nat.card differential_growth_estimate = card differential_growth_estimate := Nat.card_eq_fintype_card
    rw [e1, e2] at h1
    calc card differential_growth_estimate ≤ {f | Alg_102 g inverse_matrix_relations.y f}.ncard ^ b := h1
      _ ≤ G g ^ b := Nat.pow_le_pow_left h_finite_95.2 b
      _ ≤ G^[2] g := pow_le_iterate_succ hG (i := 1) le_rfl (by show b ≤ G g; omega)
  let ξ : differential_growth_estimate → Fin b → A := fun β k => ⟨β.1 k, by obtain ⟨w, hw⟩ := β.2; rw [← hw]; exact ((hτ w).2 k).1⟩
  have h_loc_25209 : ∀ β i, Alg_102 (G^[2] g) y' (ξ β i) := by
    intro β i
    obtain ⟨w, hw⟩ := β.2
    rw [log_height_le_of_size_bound]
    show Alg_102 (G^[2] g) intermediate_field_data_2 (β.1 i)
    rw [← hw]
    exact h_loc_576 _ ((hτ w).2 i).1 ((hτ w).2 i).2
  have h_loc_13155 : ∀ β, ((der_108 Y.D (ξ β) : A) : X.K) = der_108 D β.1 := fun β => exh_100 (ξ β)
  have h_ne_zero_915 : ∀ β, der_108 Y.D (ξ β) ≠ 0 := by
    intro β h
    obtain ⟨w, hw⟩ := β.2
    apply (hτ w).1
    have := h_loc_13155 β
    rw [h] at this
    simpa [hw] using this.symm
  obtain ⟨𝒢, h𝒢, hgate⟩ := h_loc_8218 (G^[2] g) Y (Fin X.m ⊕ Fin b) X.γ (Fin b) y' c' t' h_loc_12970 analytic_polynomial_condition_of_special_linear differential_growth_estimate ξ h_loc_9729
    h_loc_25209 h_ne_zero_915
  let z' := restrict_field_point A X.z
  have h_loc_8020 : ∀ x : A, z'.val x = X.z.val x := restrict_field_point_val A X.z
  have hR1 : X.ArithmeticScaleConditions (G^[5] g) (G (G^[5] g)) J :=
    iterated_growth_comparison h_loc_17611 hV hL hle_126 (k := 5) (by norm_num) (ranked_residue_coordinate hG (i := 0) le_rfl (by norm_num)) le_rfl
  have h_loc_21996 : X.ArithmeticScaleConditions (G^[7] g) (G (G^[7] g)) J :=
    iterated_growth_comparison h_loc_17611 hV hL hle_126 (k := 7) (by norm_num) (ranked_residue_coordinate hG (i := 0) le_rfl (by norm_num)) le_rfl
  have h_mem_1917 : ∀ f ∈ 𝒢, Alg_102 (G^[5] g) X.y (f : X.K) := fun f hf => hlo_120 f ((log_height_le_of_size_bound _ _).1 (h𝒢.2 f hf))
  have h_le_6442 : ∀ x : ℚ, 0 ≤ ht x := fun x => ((uniform_box_bounds_1.1 ℚ).2.2 x x).1
  set g2 : ℕ := 3 * (g' + 1) * (g' + 1) * G (G^[7] g) + G (G^[5] g) + 1 with h_arg_12255
  have h_le_3513 : G (G^[7] g) ≤ G^[8] g' := h_loc_12207.2.2.2.1 8 8 g g' le_rfl hgg'
  have h1 : g' + 1 ≤ G^[8] g' := ranked_residue_coordinate hG (i := 1) (h_loc_12207.1 g') (by norm_num)
  have h3 : 3 ≤ G^[8] g' := ranked_residue_coordinate hG (i := 3) (le_trans (by norm_num) (h_loc_12207.2.2.2.2.2.1 g')) (by norm_num)
  have complex_derivative_eq : 3 * (g' + 1) ≤ G^[9] g' := alg_of_size_mul_1 hG h3 h1
  have finite_module_eq : 3 * (g' + 1) * (g' + 1) ≤ G^[10] g' := alg_of_size_mul_1 hG complex_derivative_eq (ranked_residue_coordinate hG h1 (by norm_num))
  have matrix_geometry_identity : 3 * (g' + 1) * (g' + 1) * G (G^[7] g) ≤ G^[11] g' :=
    alg_of_size_mul_1 hG finite_module_eq (ranked_residue_coordinate hG h_le_3513 (by norm_num))
  have matrix_geometry_eq : 3 * (g' + 1) * (g' + 1) * G (G^[7] g) + G (G^[5] g) ≤ G^[12] g' :=
    alg_of_size_add hG matrix_geometry_identity (show G^[6] g ≤ G^[11] g' from h_loc_12207.2.2.2.1 6 11 g g' (by norm_num) hgg')
  have specialize_rename_eq_aeval : g2 ≤ G^[13] g' := alg_of_size_add hG matrix_geometry_eq (ranked_residue_coordinate hG (le_trans (by omega) h1) (by norm_num))
  have h_le_2013 : G g2 ≤ G' g' :=
    (show G g2 ≤ G^[14] g' from (hG.1 specialize_rename_eq_aeval).trans_eq (Function.iterate_succ_apply' G 13 g').symm).trans
      ((h_loc_12207.2.2.2.1 14 99 g' g' (by norm_num) le_rfl).trans (hL.2 g'))
  have hN : 3 * (g' + 1) * (g' + 1) * G (G^[7] g) ≤ G' g' :=
    (ranked_residue_coordinate hG matrix_geometry_identity (by norm_num : 11 ≤ 99)).trans (hL.2 g')
  have polynomial_matrix_identity : G (G^[7] g) ≤ G' g := (show G^[8] g ≤ G^[99] g from h_loc_12207.2.2.2.1 8 99 g g (by norm_num) le_rfl).trans (hL.2 g)
  have h_le_8283 : G^[2] g ≤ G (G^[5] g) := show G^[2] g ≤ G^[6] g from ranked_residue_coordinate hG le_rfl (by norm_num)
  have hδ : (1 : ℝ) ≤ (G (G^[5] g) : ℝ) * (1 / ((g : ℝ) + 1)) := by
    have : g + 1 ≤ G (G^[5] g) :=
      show g + 1 ≤ G^[6] g from ranked_residue_coordinate hG (i := 1) (h_loc_12207.1 g) (by norm_num)
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast this
  have h_loc_17005 : (0 : ℝ) < g2 := by positivity
  have hr : (1 : ℝ) ≤ g2 * (1 / (g2 : ℝ)) := by rw [mul_one_div_cancel h_loc_17005.ne']
  have h_le_7865 : G (G^[5] g) + finrank ℚ ℚ ≤ g2 := by rw [Module.finrank_self]; omega
  have hme_101 : ∀ f ∈ 𝒢, f ∈ z'.A := fun f hf =>
    show (f : X.K) ∈ X.z.A from hR1.2.2.2 (f : X.K) (alg_111 (h_mem_1917 f hf) (h_loc_12207.1 _).le)
  have hdisc : (G g2 : ℝ) * (1 + Real.log |((NumberField.discr ℚ : ℤ) : ℝ)|) ≤ J := by
    rw [NumberField.discr_rat]
    simp only [Int.cast_one, abs_one, Real.log_one, add_zero, mul_one]
    exact (Nat.cast_le.2 h_le_2013).trans h_loc_11949.1
  have hconst : ∀ j, (G g2 : ℝ) * ht (z'.val (c' j)) ≤ J := fun j => by
    rw [h_loc_8020]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_2013) (h_le_6442 _)).trans (h_loc_11949.2 j)
  have h_le_6485 : ∀ f ∈ 𝒢, ht (z'.val f) ≤ (G (G^[5] g) : ℝ) * J := fun f hf => by
    rw [h_loc_8020]
    exact ((hV X _ J).2 hR1 _ (h_mem_1917 f hf)).2.1
  have hgate' := hgate (G (G^[5] g)) (1 / ((g : ℝ) + 1)) (G (G^[5] g)) h_le_8283 hδ le_rfl ℚ g2 (1 / (g2 : ℝ)) h_le_7865
    hr z' J hme_101 hdisc hconst h_le_6485

  have h_loc_23171 : ¬ bounded_field_coordinates (G (G (G^[5] g))) (1 / (g2 : ℝ) * J) fun i => z'.val (Y.T i) := by
    intro hrel
    have h_loc_22248 : bounded_field_coordinates (G^[7] g) (1 / (g2 : ℝ) * J) (X.z.val ∘ t) := by
      have : (fun i => z'.val (Y.T i)) = X.z.val ∘ t := funext fun i => h_loc_8020 (t' i)
      rw [this] at hrel
      exact hrel
    have h_loc_12400 := h_inj_100 X (G^[7] g) b t (1 / (g2 : ℝ) * J) J h_loc_21996 hind
      (fun k => alg_111 (h_arg_13594 k) (ranked_residue_coordinate hG (i := 0) le_rfl (by norm_num))) h_loc_22248
    apply h_loc_9104
    right
    refine arithmetic_tuple_bound_mono h_loc_12400 polynomial_matrix_identity ?_
    have ha : (0 : ℝ) ≤ (G (G^[7] g) : ℝ) := Nat.cast_nonneg _
    have hS0 : (0 : ℝ) ≤ ∑ k, ht (X.z.val (X.c k)) := Finset.sum_nonneg fun k _ => h_le_6442 _
    have hp : (0 : ℝ) < (g' : ℝ) + 1 := by positivity
    have hp1 : (1 : ℝ) ≤ (g' : ℝ) + 1 := by simp
    have log_size_le : 3 * ((g' : ℝ) + 1) * ((g' : ℝ) + 1) * (G (G^[7] g) : ℝ) ≤ (G' g' : ℝ) := by exact_mod_cast hN
    have h_loc_6712 : 3 * ((g' : ℝ) + 1) * (G (G^[7] g) : ℝ) ≤ g2 := by
      have : 3 * (g' + 1) * G (G^[7] g) ≤ g2 := by
        rw [h_arg_12255]
        nlinarith [Nat.zero_le (G (G^[7] g)), Nat.zero_le g']
      exact_mod_cast this
    have hSM : (∑ k, ht (X.z.val (X.c k))) * (G' g' : ℝ) ≤ card X.γ * J := by
      rw [Finset.sum_mul]
      calc ∑ k, ht (X.z.val (X.c k)) * (G' g' : ℝ) ≤ ∑ _k : X.γ, J :=
            Finset.sum_le_sum fun k _ => by rw [mul_comm]; exact h_loc_11949.2 k
        _ = card X.γ * J := by simp
    have hγ : (card X.γ : ℝ) ≤ (g' : ℝ) + 1 := by exact_mod_cast (by omega : card X.γ ≤ g' + 1)
    have h_lt_1269 : (0 : ℝ) < (G' g' : ℝ) := by
      have : 0 < G' g' := lt_of_le_of_lt (Nat.zero_le g') ((h_loc_12207.1 g').trans_le
        (((h_loc_12207.2.2.2.1 1 99 g' g' (by norm_num) le_rfl)).trans (hL.2 g')))
      exact_mod_cast this
    have h_loc_9014 : (G' g' : ℝ) ≤ J := h_loc_11949.1
    exact weighted_parameter_product_bound ha hp1 h_loc_16021 log_size_le h_loc_6712 h_loc_17005 hSM hγ h_lt_1269 h_loc_9014
  let transform_germ_unique : differential_growth_estimate → ℚ := fun β => z'.val (der_108 Y.D (ξ β))
  let u : differential_growth_estimate → Fin b → ℚ := fun β i => z'.val (ξ β i)
  let cidx : Option Nat.Primes → differential_growth_estimate := fun w => ⟨τ w, w, rfl⟩
  have hu0 : ∀ β k, u β k ≠ 0 := by
    intro β k
    obtain ⟨w, hw⟩ := β.2
    show z'.val (ξ β k) ≠ 0
    rw [h_loc_8020]
    show X.z.val (β.1 k) ≠ 0
    rw [← hw]
    exact ((hV X _ J).2 hR1 _ (alg_111 ((hτ w).2 k).2
      (ranked_residue_coordinate hG (i := 0) le_rfl (by norm_num)))).1 (h_ne_zero_179 w k)
  have h_ne_41 : ∀ w, transform_germ_unique (cidx w) = X.z.val (der_108 D (τ w)) := fun w => by
    show z'.val _ = _
    rw [h_loc_8020, h_loc_13155]
  have hu : ∀ w k, u (cidx w) k = X.z.val (τ w k) := fun w k => h_loc_8020 _
  have h_loc_5629 : ∀ w, place_contribution X D (τ w) w = Real.log (rational_place_norm w (transform_germ_unique (cidx w))) -
      w.elim 0 fun q => if ∃ k, rational_place_norm w (u (cidx w) k) ≠ 1 then Real.log (q : ℕ) else 0 := by
    intro w
    simp only [place_contribution, h_ne_41, hu]
  obtain ⟨a, b', hsum⟩ := prime_subfield_estimate h_loc_18133 differential_growth_estimate (Fin b) transform_germ_unique u hu0 cidx
  refine ⟨?_, ?_⟩
  · let constraint_indicator_product : differential_growth_estimate → Set Nat.Primes := fun β => {q | transform_germ_unique β ≠ 0 ∧ rational_place_norm (some q) (transform_germ_unique β) ≠ 1}
    have dimension_eq : ∀ β, (constraint_indicator_product β).Finite := by
      intro β
      by_cases h : transform_germ_unique β = 0
      · exact Set.finite_empty.subset fun q hq => hq.1 h
      · exact (finite_rational_nonunit_places h_loc_18133 h).subset fun q hq => hq.2
    have hF : (⋃ β, (constraint_indicator_product β ∪ ⋃ k, {q : Nat.Primes | rational_place_norm (some q) (u β k) ≠ 1})).Finite :=
      Set.finite_iUnion fun β => (dimension_eq β).union (Set.finite_iUnion fun k => finite_rational_nonunit_places h_loc_18133 (hu0 β k))
    refine ((hF.image some).insert none).subset ?_
    intro w hw
    rw [Function.mem_support] at hw
    rcases w with _ | q
    · exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ ⟨q, ?_, rfl⟩
      by_contra hq
      apply hw
      simp only [Set.mem_iUnion, Set.mem_union, not_exists, not_or, Set.mem_ofPred_eq] at hq
      obtain ⟨h1, h2⟩ := hq (cidx (some q))
      have hk : ¬ ∃ k, rational_place_norm (some q) (u (cidx (some q)) k) ≠ 1 := fun ⟨k, hk⟩ => h2 k hk
      rw [h_loc_5629]
      simp only [Option.elim, hk, ite_false, sub_zero]
      by_cases h0 : transform_germ_unique (cidx (some q)) = 0
      · rw [h0]
        simp [rational_place_norm]
      · have h3 : rational_place_norm (some q) (transform_germ_unique (cidx (some q))) = 1 := by
          by_contra h3
          exact h1 ⟨h0, h3⟩
        rw [h3, Real.log_one]
  · rw [finsum_congr h_loc_5629]
    by_contra hlt
    have hlt' := lt_of_not_ge hlt
    apply h_loc_23171
    apply hgate' a b'
    rw [Module.finrank_self, Nat.cast_one, mul_one]
    have : 1 / ((g : ℝ) + 1) * J = J / (g + 1) := by ring
    rw [this]
    refine le_trans hlt'.le (le_of_eq (Eq.trans ?_ hsum.symm))
    congr 1
    funext w
    congr
    funext q
    by_cases h : ∃ k, rational_place_norm w (u (cidx w) k) ≠ 1 <;> simp only [h, ↓reduceIte]

end w_arith.V.EffectiveHeightBounds.MatrixImplicationChain
