import P.WittCoordinateLift_M05499

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ConePolynomialSystem

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 valued_extension_condition Polynomial
open SmoothCurve_1 (embedding_pair_size is_curve_cover QuadraticAlgebraPresentation bivariate_height_1)
open scoped Classical

namespace scheme_property_of_subfield

section

variable {F K L : Type} [Field F] [Algebra F base_field] [Field K] [Algebra base_field K] [Field L]
  [Algebra F L] (ρ : (base_field ≃ₐ[F] base_field) →* (K ≃+* K)) (j : L →+* K)

theorem alg_100 (h_loc_15228 : ∀ γ c, ρ γ (algebraMap base_field K c) = algebraMap base_field K (γ c))
    (hfix : ∀ γ f, ρ γ (j f) = j f)
    (hj : ∀ a : F, j (algebraMap F L a) = algebraMap base_field K (algebraMap F base_field a))
    (h_loc_10328 : ∀ a : base_field, (∀ γ : base_field ≃ₐ[F] base_field, γ a = a) → ∃ c : F, algebraMap F base_field c = a)
    (n : ℕ) : ∀ (s : Finset L), s.card = n → LinearIndepOn F id (s : Set L) →
      ∀ a : L → base_field, ∑ f ∈ s, algebraMap base_field K (a f) * j f = 0 → ∀ f ∈ s, a f = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs hli a ha pair_eq_code_of_equality eq_zero_of_rat_mul_integral
  by_contra h0
  have analytic_polynomial_condition_of_special_linear : ∑ f ∈ s, algebraMap base_field K (a f / a pair_eq_code_of_equality) * j f = 0 := by
    have e1 : ∑ f ∈ s, algebraMap base_field K (a f / a pair_eq_code_of_equality) * j f
        = algebraMap base_field K (a pair_eq_code_of_equality)⁻¹ * ∑ f ∈ s, algebraMap base_field K (a f) * j f := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [div_eq_mul_inv, map_mul]; ring
    rw [e1, ha, mul_zero]
  have h_loc_18129 : ∀ γ : base_field ≃ₐ[F] base_field, ∀ f ∈ s, γ (a f / a pair_eq_code_of_equality) = a f / a pair_eq_code_of_equality := by
    intro γ
    have h1 : ∑ f ∈ s, algebraMap base_field K (γ (a f / a pair_eq_code_of_equality) - a f / a pair_eq_code_of_equality) * j f = 0 := by
      have h2 : ρ γ (∑ f ∈ s, algebraMap base_field K (a f / a pair_eq_code_of_equality) * j f)
          = ∑ f ∈ s, algebraMap base_field K (γ (a f / a pair_eq_code_of_equality)) * j f := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [map_mul, h_loc_15228, hfix]
      rw [analytic_polynomial_condition_of_special_linear, map_zero] at h2
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← h2, analytic_polynomial_condition_of_special_linear, sub_zero]
    have h3 : γ (a pair_eq_code_of_equality / a pair_eq_code_of_equality) - a pair_eq_code_of_equality / a pair_eq_code_of_equality = 0 := by rw [div_self h0, map_one, sub_self]
    rw [← Finset.sum_erase_add _ _ eq_zero_of_rat_mul_integral, h3, map_zero, zero_mul, add_zero] at h1
    have hcard : (s.erase pair_eq_code_of_equality).card < n := by
      rw [Finset.card_erase_of_mem eq_zero_of_rat_mul_integral, ← hs]
      exact Nat.sub_lt (Finset.card_pos.2 ⟨pair_eq_code_of_equality, eq_zero_of_rat_mul_integral⟩) one_pos
    have h4 := ih _ hcard (s.erase pair_eq_code_of_equality) rfl
      (hli.mono (by rw [Finset.coe_erase]; exact Set.sdiff_subset)) _ h1
    intro f hf
    by_cases hff : f = pair_eq_code_of_equality
    · subst hff; rw [div_self h0, map_one]
    · exact sub_eq_zero.1 (h4 f (Finset.mem_erase.2 ⟨hff, hf⟩))
  have hex : ∀ f ∈ s, ∃ c : F, algebraMap F base_field c = a f / a pair_eq_code_of_equality :=
    fun f hf => h_loc_10328 _ fun γ => h_loc_18129 γ f hf
  choose! e he using hex
  have hsum : ∑ f ∈ s, e f • (id f : L) = 0 := by
    apply j.injective
    rw [map_sum, map_zero, ← analytic_polynomial_condition_of_special_linear]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [id, Algebra.smul_def, map_mul, hj, he f hf]
  have h5 := linearIndepOn_finset_iff.1 hli e hsum pair_eq_code_of_equality eq_zero_of_rat_mul_integral
  have abv_100 := he pair_eq_code_of_equality eq_zero_of_rat_mul_integral
  rw [h5, map_zero, div_self h0] at abv_100
  exact zero_ne_one abv_100

theorem ten_variable_degree_induction (E : Type) [Field E] [Algebra E base_field] (R : Set K)
    (h_loc_15228 : ∀ γ c, ρ γ (algebraMap base_field K c) = algebraMap base_field K (γ c))
    (hfix : ∀ γ f, ρ γ (j f) = j f)
    (hj : ∀ a : F, j (algebraMap F L a) = algebraMap base_field K (algebraMap F base_field a))
    (h_loc_10328 : ∀ a : base_field, (∀ γ : base_field ≃ₐ[F] base_field, γ a = a) → ∃ c : F, algebraMap F base_field c = a)
    (h_loc_4442 : ∀ a : base_field, (∀ γ : base_field ≃ₐ[F] base_field, (∀ x : E, γ (algebraMap E base_field x) =
      algebraMap E base_field x) → γ a = a) → ∃ c : E, algebraMap E base_field c = a)
    (hR : ∀ (s : Finset L) (e : L → E),
      ∑ f ∈ s, algebraMap base_field K (algebraMap E base_field (e f)) * j f ∈ R)
    (n : ℕ) : ∀ (s : Finset L), s.card = n → ∀ (a : L → base_field) (y : K),
      y = ∑ f ∈ s, algebraMap base_field K (a f) * j f →
      (∀ γ : base_field ≃ₐ[F] base_field, (∀ x : E, γ (algebraMap E base_field x) = algebraMap E base_field x) →
        ρ γ y = y) → y ∈ R := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs a y hy hfy
  by_cases hli : LinearIndepOn F id (s : Set L)
  · have period_pairing_add_left_1 : ∀ f ∈ s, ∀ γ : base_field ≃ₐ[F] base_field, (∀ x : E, γ (algebraMap E base_field x) =
        algebraMap E base_field x) → γ (a f) = a f := by
      intro f hf γ hγ
      have h1 : ∑ f ∈ s, algebraMap base_field K (γ (a f) - a f) * j f = 0 := by
        have h2 : ρ γ y = ∑ f ∈ s, algebraMap base_field K (γ (a f)) * j f := by
          rw [hy, map_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [map_mul, h_loc_15228, hfix]
        rw [hfy γ hγ] at h2
        simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← h2, ← hy, sub_self]
      exact sub_eq_zero.1 (alg_100 ρ j h_loc_15228 hfix hj h_loc_10328 _ s rfl hli _ h1 f hf)
    have hex : ∀ f ∈ s, ∃ c : E, algebraMap E base_field c = a f :=
      fun f hf => h_loc_4442 _ (period_pairing_add_left_1 f hf)
    choose! e he using hex
    have h3 : y = ∑ f ∈ s, algebraMap base_field K (algebraMap E base_field (e f)) * j f := by
      rw [hy]; exact Finset.sum_congr rfl fun f hf => by rw [he f hf]
    rw [h3]; exact hR s e
  · obtain ⟨g, hg, pair_eq_code_of_equality, eq_zero_of_rat_mul_integral, hg0⟩ := not_linearIndepOn_finset_iff.1 hli
    have hg' : ∑ f ∈ s, algebraMap base_field K (algebraMap F base_field (g f)) * j f = 0 := by
      rw [← map_zero j, ← hg, map_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [id, Algebra.smul_def, map_mul, hj]
    have hu : algebraMap F base_field (g pair_eq_code_of_equality) ≠ 0 := (_root_.map_ne_zero _).2 hg0
    have hy' : y = ∑ f ∈ s.erase pair_eq_code_of_equality, algebraMap base_field K
        (a f - a pair_eq_code_of_equality / algebraMap F base_field (g pair_eq_code_of_equality) * algebraMap F base_field (g f)) * j f := by
      have h1 : ∑ f ∈ s, algebraMap base_field K
          (a f - a pair_eq_code_of_equality / algebraMap F base_field (g pair_eq_code_of_equality) * algebraMap F base_field (g f)) * j f = y := by
        have h4 : ∑ f ∈ s, algebraMap base_field K (a pair_eq_code_of_equality / algebraMap F base_field (g pair_eq_code_of_equality)) *
            algebraMap base_field K (algebraMap F base_field (g f)) * j f = 0 := by
          simp only [mul_assoc, ← Finset.mul_sum, hg', mul_zero]
        simp only [map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, ← hy, h4, sub_zero]
      have h2 : a pair_eq_code_of_equality - a pair_eq_code_of_equality / algebraMap F base_field (g pair_eq_code_of_equality) * algebraMap F base_field (g pair_eq_code_of_equality) = 0 := by
        rw [div_mul_cancel₀ _ hu, sub_self]
      rw [← h1, ← Finset.sum_erase_add _ _ eq_zero_of_rat_mul_integral, h2, map_zero, zero_mul, add_zero]
    have hcard : (s.erase pair_eq_code_of_equality).card < n := by
      rw [Finset.card_erase_of_mem eq_zero_of_rat_mul_integral, ← hs]
      exact Nat.sub_lt (Finset.card_pos.2 ⟨pair_eq_code_of_equality, eq_zero_of_rat_mul_integral⟩) one_pos
    exact ih _ hcard (s.erase pair_eq_code_of_equality) rfl _ y hy' hfy

theorem is_unit_of_specialized_block_matrix (hj : ∀ a : F, j (algebraMap F L a) = algebraMap base_field K (algebraMap F base_field a))
    (hint : ∀ c : base_field, IsIntegral F c)
    (hadj : IntermediateField.adjoin base_field (Set.range j) = ⊤) (y : K) :
    ∃ (s : Finset L) (a : L → base_field), y = ∑ f ∈ s, algebraMap base_field K (a f) * j f := by
  let : Algebra L K := j.toAlgebra
  have hintA : ∀ x ∈ Algebra.adjoin base_field (Set.range j), IsIntegral L x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      exact isIntegral_algebraMap (R := L) (A := K) (x := f)
    | algebraMap c =>
      obtain ⟨q, hq, tan_101⟩ := hint c
      refine ⟨q.map (algebraMap F L), hq.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have e1 : (algebraMap L K).comp (algebraMap F L)
          = (algebraMap base_field K).comp (algebraMap F base_field) := RingHom.ext fun a => hj a
      rw [e1, ← Polynomial.hom_eval₂, tan_101, map_zero]
    | add x y _ _ hx hy => exact hx.add hy
    | mul x y _ _ hx hy => exact hx.mul hy
  have hinv : ∀ x ∈ Algebra.adjoin base_field (Set.range j),
      x⁻¹ ∈ Algebra.adjoin base_field (Set.range j) := by
    intro x hx
    let scale_dominates_family : Subalgebra L K :=
      { (Algebra.adjoin base_field (Set.range j)).toSubsemiring with
        algebraMap_mem' := fun f => Algebra.subset_adjoin ⟨f, rfl⟩ }
    have e2 : Algebra.adjoin L {x} ≤ scale_dominates_family := Algebra.adjoin_le (Set.singleton_subset_iff.2 hx)
    exact e2 (hintA x hx).inv_mem_adjoin
  have szp_100 : ∀ x, x ∈ Algebra.adjoin base_field (Set.range j) := by
    intro x
    have h1 : IntermediateField.adjoin base_field (Set.range j) ≤
        (Algebra.adjoin base_field (Set.range j)).toIntermediateField hinv :=
      IntermediateField.adjoin_le_iff.2 fun z hz => Algebra.subset_adjoin hz
    have h2 : x ∈ IntermediateField.adjoin base_field (Set.range j) := by
      rw [hadj]; exact IntermediateField.mem_top
    exact h1 h2
  have hy : y ∈ Submodule.span base_field (Set.range j) := by
    have h1 : y ∈ Subalgebra.toSubmodule (Algebra.adjoin base_field (Set.range j)) := szp_100 y
    rw [Algebra.adjoin_eq_span] at h1
    refine Submodule.span_mono ?_ h1
    intro z hz
    have h3 : Submonoid.closure (Set.range j) ≤ MonoidHom.mrange j :=
      Submonoid.closure_le.2 (by rintro _ ⟨f, rfl⟩; exact ⟨f, rfl⟩)
    obtain ⟨f, hf⟩ := h3 hz
    exact ⟨f, hf⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
  refine ⟨c.support, c, ?_⟩
  rw [← hc, Finsupp.sum]
  exact Finset.sum_congr rfl fun f _ => Algebra.smul_def _ _

end

end scheme_property_of_subfield

theorem scheme_property_of_subfield : number_field_abs_height_condition := by
  intro hS hPL F K _ _ _ _ _ _ C j hL n P hP E _ _ _ _ C' p hcomp hbc
  have : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  obtain ⟨i, hi1, norm_inv_two_mul_i_le_one, -⟩ := hS.integral_subfield_condition F E C C' p hbc
  let : Algebra C.field C'.field := i.toAlgebra
  let : Algebra F C'.field := ((algebraMap E C'.field).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F C.field C'.field := IsScalarTower.of_algebraMap_eq fun a => (hi1 a).symm
  have : IsScalarTower F E C'.field := IsScalarTower.of_algebraMap_eq fun a => rfl
  have ring_hom_ext_of_surjective_mod := hS.algebra_condition F C.field E C'.field (hS.differential_membership_iff F C).1 inferInstance norm_inv_two_mul_i_le_one
  have := ring_hom_ext_of_surjective_mod.1
  let : Algebra F K := ((algebraMap base_field K).comp (algebraMap F base_field)).toAlgebra
  let f : C.field →ₐ[F] K := { j with commutes' := fun a => hL.1 a }
  let g : E →ₐ[F] K :=
    { (algebraMap base_field K).comp (algebraMap E base_field) with
      commutes' := fun a => congrArg (algebraMap base_field K) (hcomp a) }
  let J := Algebra.pushoutDesc C'.field f g fun x y => mul_comm _ _
  have hJi : ∀ x, J (i x) = j x := fun x => Algebra.pushoutDesc_left C'.field f g _ x
  have h_le_8273 : ∀ e, J (algebraMap E C'.field e) = algebraMap base_field K (up e) :=
    fun e => Algebra.pushoutDesc_right C'.field f g _ e
  have h_loc_9290 : ∀ (γ : base_field ≃ₐ[F] base_field) x, P.ρ γ (j x) = j x :=
    fun γ x => (hP (j x)).2 ⟨x, rfl⟩ γ fun a => γ.commutes a
  refine ⟨J.toRingHom, ⟨fun e => h_le_8273 e, ?_⟩, fun y => ⟨fun hy => ?_, ?_⟩⟩
  · rw [eq_top_iff, ← hL.2]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨x, rfl⟩
    exact ⟨i x, hJi x⟩
  · have : IsScalarTower F E base_field := IsScalarTower.of_algebraMap_eq fun a => (hcomp a).symm
    have : IsScalarTower ℚ F base_field := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    have h_loc_13087 : ∀ a : base_field, (∀ γ : base_field ≃ₐ[F] base_field, γ a = a) → ∃ c : F, up c = a :=
      fun a h => (hPL.plain F).2.2.1 a h
    have h_loc_4442 : ∀ a : base_field, (∀ γ : base_field ≃ₐ[F] base_field, (∀ x : E, γ (up x) = up x) → γ a = a) →
        ∃ c : E, up c = a :=
      fun a h => (hPL.plain E).2.2.1 a fun γ => h (γ.restrictScalars F) fun x => γ.commutes x
    have hint : ∀ c : base_field, IsIntegral F c :=
      fun c => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).isIntegral.tower_top
    obtain ⟨s, a, hsa⟩ := scheme_property_of_subfield.is_unit_of_specialized_block_matrix j hL.1 hint hL.2 y
    refine scheme_property_of_subfield.ten_variable_degree_induction P.ρ j E _ P.map_aeval_eq_aeval_map_of_compatible h_loc_9290 hL.1 h_loc_13087 h_loc_4442 ?_ _ s rfl a y hsa hy
    intro s e
    refine ⟨∑ x ∈ s, algebraMap E C'.field (e x) * i x, ?_⟩
    show J _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [map_mul, h_le_8273, hJi]
  · rintro ⟨c, rfl⟩
    let T : Subfield K :=
      { carrier := {y | P.cartier_image_condition E y}
        mul_mem' := fun {a b} ha hb γ hγ => by rw [map_mul, ha γ hγ, hb γ hγ]
        one_mem' := fun γ _ => map_one _
        add_mem' := fun {a b} ha hb γ hγ => by rw [map_add, ha γ hγ, hb γ hγ]
        zero_mem' := fun γ _ => map_zero _
        neg_mem' := fun {a} ha γ hγ => by rw [map_neg, ha γ hγ]
        inv_mem' := fun a ha γ hγ => by rw [map_inv₀, ha γ hγ] }
    let T' : IntermediateField E C'.field :=
      (T.comap J.toRingHom).toIntermediateField fun e γ hγ => by
        show P.ρ γ (J (algebraMap E C'.field e)) = J (algebraMap E C'.field e)
        rw [h_le_8273, P.map_aeval_eq_aeval_map_of_compatible, hγ]
    have h1 : IntermediateField.adjoin E (Set.range i) ≤ T' := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨x, rfl⟩ γ _
      show P.ρ γ (J (i x)) = J (i x)
      rw [hJi, h_loc_9290]
    rw [norm_inv_two_mul_i_le_one] at h1
    exact h1 IntermediateField.mem_top

end w_arith.ValuedFieldExtensions_5.ConePolynomialSystem
