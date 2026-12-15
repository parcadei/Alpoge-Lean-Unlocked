import P.SlopeComparisonHypotheses_M58392

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

open Module IntermediateField
open scoped LaurentSeries

theorem order_map_of_unit_multiplier {k : Type} [Field k] {μ : kˣ} {Φ : k⸨X⸩ ≃ₐ[k] k⸨X⸩}
    (h : Genus_1.has_unit_multiplier μ Φ) (y : k⸨X⸩) : (Φ y).order = y.order := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  obtain ⟨h1, h2⟩ := h y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
  exact (HahnSeries.order_le_of_coeff_ne_zero (h2 ▸ mul_ne_zero (Units.ne_zero _)
    (HahnSeries.coeff_order_eq_zero.not.2 hy))).antisymm (not_lt.1 fun hlt =>
      (map_ne_zero Φ).2 hy (HahnSeries.coeff_order_eq_zero.1 (h1 _ hlt)))

theorem laurent_embedding_smul_1 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (a : k)
    (f : K) : j (a • f) = a • j f := by
  rw [Algebra.smul_def, map_mul, j.commutes, Genus_1.laurent_series_smul_eq_mul]

theorem adjoin_inv_eq_adjoin {k K : Type} [Field k] [Field K] [Algebra k K] (x : K) : k⟮x⁻¹⟯ = k⟮x⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k x)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self k x⁻¹)))

theorem order_inv_and_leading_coeff_mul {k : Type} [Field k] {x : k⸨X⸩} (hx : x ≠ 0) :
    x⁻¹.order = -x.order ∧ x.coeff x.order * x⁻¹.coeff x⁻¹.order = 1 := by
  have h0 : x⁻¹ ≠ 0 := inv_ne_zero hx
  have e := HahnSeries.order_mul hx h0
  rw [mul_inv_cancel₀ hx, HahnSeries.order_one] at e
  refine ⟨by omega, ?_⟩
  have := HahnSeries.coeff_mul_order_add_order x x⁻¹
  rw [mul_inv_cancel₀ hx, ← e, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq] at this
  simpa using this.symm

theorem finite_dimensional_of_finite_orders {k V : Type} [Field k] [AddCommGroup V] [Module k V] (ι : V →+ k⸨X⸩)
    (hι : Function.Injective ι) (hs : ∀ (a : k) v, ι (a • v) = a • ι v) (W : Submodule k V)
    (h : {n : ℤ | ∃ v ∈ W, v ≠ 0 ∧ (ι v).order = n}.Finite) :
    FiniteDimensional k W ∧ finrank k W = {n : ℤ | ∃ v ∈ W, v ≠ 0 ∧ (ι v).order = n}.ncard := by
  generalize hn : {n : ℤ | ∃ v ∈ W, v ≠ 0 ∧ (ι v).order = n}.ncard = n
  induction n generalizing W with
  | zero =>
    obtain rfl : W = ⊥ := (Submodule.eq_bot_iff _).2 fun v wed_100 => by_contra fun h0 =>
      ((Set.ncard_eq_zero h).1 hn).subset ⟨v, wed_100, h0, rfl⟩
    exact ⟨inferInstance, finrank_bot k V⟩
  | succ n ih =>
    obtain ⟨_, ⟨w, hw, hw0, rfl⟩, stable_subspace_of_commuting_span⟩ :=
      Set.exists_min_image _ id h (Set.nonempty_of_ncard_ne_zero (by omega))
    have ne : ∀ v ≠ 0, ι v ≠ 0 := fun v wed_100 h0 => wed_100 (hι (h0.trans ι.map_zero.symm))
    let l : V →ₗ[k] k :=
      { toFun := fun v => (ι v).coeff (ι w).order, map_add' := by simp, map_smul' := by simp [hs] }
    have hl : l w ≠ 0 := HahnSeries.coeff_order_eq_zero.not.2 (ne w hw0)
    have hS : {n : ℤ | ∃ v ∈ W ⊓ LinearMap.ker l, v ≠ 0 ∧ (ι v).order = n} =
        {n : ℤ | ∃ v ∈ W, v ≠ 0 ∧ (ι v).order = n} \ {(ι w).order} := by
      ext m
      constructor
      · rintro ⟨v, ⟨wed_100, hv'⟩, h0, rfl⟩
        exact ⟨⟨v, wed_100, h0, rfl⟩, fun e => ne v h0 (HahnSeries.coeff_order_eq_zero.1 (e ▸ hv'))⟩
      · rintro ⟨⟨v, wed_100, h0, rfl⟩, e⟩
        exact ⟨v, ⟨wed_100, HahnSeries.coeff_eq_zero_of_lt_order
          (lt_of_le_of_ne (stable_subspace_of_commuting_span _ ⟨v, wed_100, h0, rfl⟩) (Ne.symm e))⟩, h0, rfl⟩
    obtain ⟨_, hf⟩ := ih (W ⊓ LinearMap.ker l) (hS ▸ h.sdiff) (by
      rw [hS, Set.ncard_sdiff_singleton_of_mem (by exact ⟨w, hw, hw0, rfl⟩), hn]; rfl)
    have hW : W = W ⊓ LinearMap.ker l ⊔ k ∙ w := by
      refine le_antisymm (fun v wed_100 => Submodule.mem_sup.2 ⟨v - (l v / l w) • w,
        Submodule.mem_inf.2 ⟨W.sub_mem wed_100 (W.smul_mem _ hw), ?_⟩, _,
        Submodule.smul_mem _ (l v / l w) (Submodule.mem_span_singleton_self w), by simp⟩)
        (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).2 hw))
      simp [hl]
    have key := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ LinearMap.ker l) (k ∙ w)
    rw [((Submodule.disjoint_span_singleton' hw0).2 fun e => hl (Submodule.mem_inf.1 e).2).eq_bot,
      finrank_bot, finrank_span_singleton hw0, hf, ← hW] at key
    exact ⟨hW ▸ inferInstance, key⟩

def order_filtration {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (d : ℕ) :
    Submodule k K where
  carrier := {f | PolynomialLinearAlgebra_1.Field.regular_at_laurent_place j f ∧ ∀ n < -(d : ℤ), (j f).coeff n = 0}
  add_mem' := fun ha hb => ⟨fun P hP hz => add_mem (ha.1 P hP hz) (hb.1 P hP hz), fun n hn => by
    rw [map_add, HahnSeries.coeff_add, ha.2 n hn, hb.2 n hn, add_zero]⟩
  zero_mem' := ⟨fun P _ _ => zero_mem P, fun n _ => by rw [map_zero, HahnSeries.coeff_zero]⟩
  smul_mem' := fun a f hf => ⟨fun P hP hz => Algebra.smul_def a f ▸ mul_mem (hP a) (hf.1 P hP hz),
    fun n hn => by rw [laurent_embedding_smul_1, HahnSeries.coeff_smul, hf.2 n hn, smul_zero]⟩

theorem laurent_regularity_of_one_pole {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ}
    (c : Genus_1.OppositeUnipotentFactorization.CoreHypotheses) (j : K →ₐ[k] k⸨X⸩)
    (hP : ∀ y, y ∈ regular_away_from_pole_algebra j ↔ ∃ f, PolynomialLinearAlgebra_1.Field.regular_at_laurent_place j f ∧ j f = y)
    (hg : DifferentialExactness.laurent_subalgebra_condition g (regular_away_from_pole_algebra j)) {d : ℕ} (hd : 2 * g ≤ d) :
    FiniteDimensional k (order_filtration j d) ∧ finrank k (order_filtration j d) + g = d + 1 ∧
      ∃ f ∈ order_filtration j d, Genus_1.laurent_series_condition d (j f) := by
  obtain ⟨C, hC, -, hr⟩ := (c.specializes_to_endomorphism_polynomial.polynomial_linear_independence k g _).1 hg.1 hg.2
  have hm : ∀ i ≥ 2 * g, C.f i ∈ regular_away_from_pole_algebra j ∧ Genus_1.laurent_series_condition i (C.f i) :=
    fun i hi => ⟨hr ▸ Algebra.subset_adjoin ⟨i, rfl⟩, (c.specializes_to_endomorphism_polynomial.core_identity_2 k g C hC).2.1 i hi⟩
  set G := {n : ℕ | ∀ f ∈ regular_away_from_pole_algebra j, f.order ≠ -n}
  have hG : G ⊆ Set.Iic d := fun i hi => Set.mem_Iic.2 <| not_lt.1 fun hl => by
    obtain ⟨h1, h2, h3⟩ := hm i (hd.trans hl.le)
    have h0 : (C.f i).coeff (-i) ≠ 0 := h2 ▸ one_ne_zero
    exact hi _ h1 (le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0)
      ((HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero h0)).2 h3))
  have ho : {n : ℤ | ∃ v ∈ order_filtration j d, v ≠ 0 ∧ (j v).order = n} =
      (fun i : ℕ => -(i : ℤ)) '' (Set.Iic d \ G) := by
    ext n
    constructor
    · rintro ⟨v, wed_100, h0, rfl⟩
      have h1 := hg.1 _ ((hP _).2 ⟨v, wed_100.1, rfl⟩)
      have h2 := (HahnSeries.le_order_iff_forall ((map_ne_zero j).2 h0)).2 wed_100.2
      exact ⟨(-(j v).order).toNat, ⟨Set.mem_Iic.2 (by omega),
        fun H => H _ ((hP _).2 ⟨v, wed_100.1, rfl⟩) (by omega)⟩, by simp only; omega⟩
    · rintro ⟨i, ⟨hi, H⟩, rfl⟩
      obtain ⟨y, hy, h0, hn⟩ : ∃ y ∈ regular_away_from_pole_algebra j, y ≠ 0 ∧ y.order = -i := by
        rcases i.eq_zero_or_pos with rfl | hi
        · exact ⟨1, one_mem _, one_ne_zero, by simp⟩
        by_contra! H'
        refine H fun y hy e => H' y hy ?_ e
        rintro rfl
        simp only [HahnSeries.order_zero] at e
        omega
      obtain ⟨f, hf, rfl⟩ := (hP y).1 hy
      have := Set.mem_Iic.1 hi
      exact ⟨f, ⟨hf, fun n h => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩,
        (map_ne_zero j).1 h0, hn⟩
  obtain ⟨h1, h2⟩ := finite_dimensional_of_finite_orders (j : K →+ k⸨X⸩) j.injective (laurent_embedding_smul_1 j)
    (order_filtration j d) (ho ▸ ((Set.finite_Iic d).subset Set.sdiff_subset).image _)
  refine ⟨h1, ?_, ?_⟩
  · have h3 : G.ncard = g := by rw [Set.ncard_def, hg.2]; rfl
    rw [h2.trans (congrArg _ ho),
      Set.ncard_image_of_injective _ fun a b h => by simpa using h, ← h3,
      Set.ncard_sdiff_add_ncard_of_subset hG (Set.finite_Iic d), Set.ncard_Iic_nat]
  · obtain ⟨f, hf, e⟩ := (hP _).1 (hm d hd).1
    exact ⟨f, ⟨hf, e ▸ (hm d hd).2.2⟩, e ▸ (hm d hd).2⟩

theorem integral_matrix_criterion_2 : theta_embedding_of_polynomial_pair := by
  intro finite_closure_of_mul_sub_mul sd F K _ _ _ _ g w O j hO hg ht V φ hk
  obtain ⟨κ, L, _, _, _, ρ, hV, hon, hc, h_mem_2490, hnc, exists_weighted_homogeneous_monic_relation⟩ := hk
  let red : ∀ ψ : V, ρ ψ ∉ (algebraMap κ L).range → finrank κ⟮ρ ψ⟯ L = finrank F⟮ψ.1⟯ K →
      PolynomialLinearAlgebra_1.Field.ResidueFieldSpecialization F K g := fun ψ h1 h2 =>
    { w := w, O := O.toSubring, V := V, κ := κ, L := L, ρ := ρ, φ := ψ,
      mem := fun a => ⟨hO a, hV a⟩, exists_theta_mem_mul_with_smul_identity := hon, constants := hc, prime_matrix_condition_of_siegel_geometry := ⟨hg, h_mem_2490⟩,
      regular := ⟨h1, h2⟩ }
  have quotient_is_noetherian_of_generators := finite_closure_of_mul_sub_mul.regular F K g (red φ hnc exists_weighted_homogeneous_monic_relation)
  have hz : ∀ f : V, ρ f = 0 ↔ V.valuation f.1 < 1 := quotient_is_noetherian_of_generators.2.1
  have com_102 : ∀ f : K, ∃ a : F, V.valuation f = V.valuation (algebraMap F K a) := quotient_is_noetherian_of_generators.2.2.1
  have h_loc_15536 : ∀ a : F, algebraMap F K a ∈ V ↔ a ∈ O := fun a => (hV a).trans (hO a).symm
  have : Finite κ := quotient_is_noetherian_of_generators.1
  have h_le_170 : ρ φ ≠ 0 := fun h => hnc ⟨0, by rw [h, map_zero]⟩
  have h_loc_2569 : V.valuation φ.1 = 1 :=
    le_antisymm ((V.valuation_le_one_iff _).2 φ.2) (not_lt.1 fun h => h_le_170 ((hz φ).2 h))
  have h_ne_zero_1164 : φ.1 ≠ 0 := fun h => by simp [h] at h_loc_2569
  have hinv : φ.1⁻¹ ∈ V := (V.valuation_le_one_iff _).1 (by rw [map_inv₀, h_loc_2569, inv_one])
  let φ' : V := ⟨φ.1⁻¹, hinv⟩
  have h_loc_17569 : ρ φ' = (ρ φ)⁻¹ := eq_inv_of_mul_eq_one_right (by
    rw [← map_mul, ← map_one ρ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ h_ne_zero_1164))
  have h_loc_5992 : ρ φ' ∉ (algebraMap κ L).range := fun ⟨c, e⟩ =>
    hnc ⟨c⁻¹, by rw [map_inv₀, e, h_loc_17569, inv_inv]⟩
  have h_le_2070 : finrank κ⟮ρ φ'⟯ L = finrank F⟮φ'.1⟯ K := by
    rw [h_loc_17569]
    show finrank κ⟮(ρ φ)⁻¹⟯ L = finrank F⟮φ.1⁻¹⟯ K
    rw [adjoin_inv_eq_adjoin, adjoin_inv_eq_adjoin]
    exact exists_weighted_homogeneous_monic_relation
  obtain ⟨ψ, h1, h2, hfin⟩ : ∃ (ψ : V) (h1 : ρ ψ ∉ (algebraMap κ L).range)
      (h2 : finrank κ⟮ρ ψ⟯ L = finrank F⟮ψ.1⟯ K), (red ψ h1 h2).residue_specialization_compatible j := by
    by_cases hA : 0 ≤ (j φ.1).order ∧ (j φ.1).coeff 0 ∈ O
    · exact ⟨φ, hnc, exists_weighted_homogeneous_monic_relation, ht, hA.1, hA.2⟩
    refine ⟨φ', h_loc_5992, h_le_2070, ht, ?_⟩
    have hx : j φ.1 ≠ 0 := (map_ne_zero j).2 h_ne_zero_1164
    obtain ⟨e1, e2⟩ := order_inv_and_leading_coeff_mul hx
    have hj' : j φ'.1 = (j φ.1)⁻¹ := map_inv₀ j _
    show 0 ≤ (j φ'.1).order ∧ (j φ'.1).coeff 0 ∈ O
    rw [hj']
    by_cases hneg : (j φ.1).order < 0
    · have hp : 0 < (j φ.1)⁻¹.order := by omega
      exact ⟨hp.le, by rw [HahnSeries.coeff_eq_zero_of_lt_order hp]; exact O.zero_mem⟩
    · have h0 : 0 ≤ (j φ.1).order := not_lt.1 hneg
      have hc0 : (j φ.1).coeff 0 ∉ O := fun h => hA ⟨h0, h⟩
      have eva_108 : (j φ.1).coeff 0 ≠ 0 := fun h => hc0 (h ▸ O.zero_mem)
      have ho : (j φ.1).order = 0 := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero eva_108) h0
      rw [ho, neg_zero] at e1
      rw [ho, e1] at e2
      refine ⟨e1.ge, ?_⟩
      rw [eq_inv_of_mul_eq_one_right e2]
      exact (O.mem_or_inv_mem _).resolve_left hc0
  obtain ⟨μ, Φ, τ, j', hΦ, hτ, hj', hle_121⟩ : ∃ (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (τ : O.toSubring →+* κ)
      (j' : L →ₐ[κ] κ⸨X⸩), Genus_1.has_unit_multiplier μ Φ ∧ Function.Surjective τ ∧ (∃ t, (j' t).order = 1) ∧
      ∀ f : V, PolynomialLinearAlgebra_1.Field.regular_at_laurent_place j f.1 → PolynomialLinearAlgebra_1.Field.regular_at_laurent_place j' (ρ f) ∧
        ∃ y : (O.toSubring)⸨X⸩, y.map O.toSubring.subtype = Φ (j f.1) ∧ y.map τ = j' (ρ f) :=
    finite_closure_of_mul_sub_mul.expansion F K g (red ψ h1 h2) j hfin
  have : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  have exists_det_difference_representation : ∀ b : O.toSubring, τ b ≠ 0 → (b : F)⁻¹ ∈ O := fun b hb => by
    have hu : IsUnit b := by
      by_contra h
      exact hb (((IsLocalRing.ker_eq_maximalIdeal τ hτ).symm ▸
        (IsLocalRing.mem_maximalIdeal b).2 h : b ∈ RingHom.ker τ))
    obtain ⟨v, wed_100⟩ := hu.exists_right_inv
    have e : (b : F) * v = 1 := by exact_mod_cast congrArg Subtype.val wed_100
    rw [← eq_inv_of_mul_eq_one_right e]
    exact v.2
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ (f : K) (a : F) n, (Φ (j (a • f))).coeff n = a * (Φ (j f)).coeff n := fun f a n => by
    rw [laurent_embedding_smul_1, Genus_1.series_equiv_map_smul, Genus_1.laurent_series_smul_eq_mul,
      Genus_1.algebra_map_eq_single_zero_3, HahnSeries.coeff_single_zero_mul]
  have h_loc_16179 : ∀ (f : V) (y : (O.toSubring)⸨X⸩), y.map O.toSubring.subtype = Φ (j f.1) →
      ∀ n, (y.coeff n : F) = (Φ (j f.1)).coeff n := fun f y hy n => by
    rw [← hy, HahnSeries.map_coeff]
    rfl
  refine ⟨μ, Φ, hΦ, fun f hf => ⟨fun h_ne_zero_128 n => ?_, fun hc1 => ?_⟩, fun n hn => ?_⟩
  · obtain ⟨-, y, hy, -⟩ := hle_121 ⟨f, h_ne_zero_128⟩ hf
    rw [← h_loc_16179 _ y hy n]
    exact (hO _).1 (y.coeff n).2
  · by_contra h_ne_zero_128
    have eq_zero_of_rat_mul_integral : f ≠ 0 := fun h => h_ne_zero_128 (h ▸ V.zero_mem)
    obtain ⟨a, ha⟩ := com_102 f
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero, map_eq_zero] at ha
      exact eq_zero_of_rat_mul_integral ha
    have h_mem_745 : a ∉ O := fun h => h_ne_zero_128 ((V.valuation_le_one_iff f).1
      (ha.trans_le ((V.valuation_le_one_iff _).2 ((h_loc_15536 a).2 h))))
    have hb : a⁻¹ ∈ O := (O.mem_or_inv_mem a).resolve_left h_mem_745
    have h_le_3732 : V.valuation (a⁻¹ • f) = 1 := by
      rw [Algebra.smul_def, map_mul, ha, map_inv₀, map_inv₀, inv_mul_cancel₀]
      exact (map_ne_zero _).2 ((map_ne_zero _).2 ha0)
    have h_loc_5717 : a⁻¹ • f ∈ V := (V.valuation_le_one_iff _).1 h_le_3732.le
    have h_loc_11003 : PolynomialLinearAlgebra_1.Field.regular_at_laurent_place j (a⁻¹ • f) := fun P hP hz' => by
      rw [Algebra.smul_def]
      exact mul_mem (hP _) (hf P hP hz')
    obtain ⟨-, y, hy, hy'⟩ := hle_121 ⟨_, h_loc_5717⟩ h_loc_11003
    have h_loc_878 : τ ⟨a⁻¹, hb⟩ = 0 := by
      by_contra H
      exact h_mem_745 (by simpa using exists_det_difference_representation _ H)
    have house_zero_2 : j' (ρ ⟨_, h_loc_5717⟩) = 0 := by
      rw [← hy']
      ext n
      have e2 : y.coeff n = ⟨a⁻¹, hb⟩ * ⟨_, (hO _).2 (hc1 n)⟩ := Subtype.ext (by
        rw [h_loc_16179 _ y hy n]
        exact co_mul_vec_eq_map_of_real_mul_vec f a⁻¹ n)
      rw [HahnSeries.map_coeff, e2, map_mul, h_loc_878, zero_mul]
      rfl
    exact ((hz ⟨_, h_loc_5717⟩).1 ((map_eq_zero j').1 house_zero_2)).ne h_le_3732
  · have c := finite_closure_of_mul_sub_mul.cells
    have hPK := (finite_closure_of_mul_sub_mul.absolute_value_extension_laws F K g j hg ht).1
    have hPL := (finite_closure_of_mul_sub_mul.absolute_value_extension_laws κ L g j' h_mem_2490 hj').1
    obtain ⟨hfK, eK, -⟩ := laurent_regularity_of_one_pole c j hPK (finite_closure_of_mul_sub_mul.card_mul_error_le F K g j hg ht).1 hn
    obtain ⟨_, eL, z, h_mem_2075, hm⟩ :=
      laurent_regularity_of_one_pole c j' hPL (finite_closure_of_mul_sub_mul.card_mul_error_le κ L g j' h_mem_2490 hj').1 hn
    obtain ⟨W, hW, hdim⟩ : ∃ W : Submodule κ L,
        (W : Set L) = ρ '' {f : V | f.1 ∈ order_filtration j n} ∧
          finrank κ W = finrank F (order_filtration j n) :=
      finite_closure_of_mul_sub_mul.field_polynomial_data F K g (red ψ h1 h2) _ hfK
    have low : ∀ {f : V} {y : (O.toSubring)⸨X⸩}, f.1 ∈ order_filtration j n →
        y.map O.toSubring.subtype = Φ (j f.1) → ∀ m < -(n : ℤ), y.coeff m = 0 :=
      fun hf hy m hm => Subtype.ext ((h_loc_16179 _ _ hy m).trans ((hΦ _ _ hf.2).1 m hm))
    have key : W = order_filtration j' n := by
      refine Submodule.eq_of_le_of_finrank_eq (fun x hx => ?_) (by omega)
      obtain ⟨f, hf, rfl⟩ := hW.le hx
      obtain ⟨h, y, hy, hy'⟩ := hle_121 f hf.1
      exact ⟨h, fun m hm => by rw [← hy', HahnSeries.map_coeff, low hf hy m hm, map_zero]⟩
    obtain ⟨f, hf, rfl⟩ := hW.le (key.ge h_mem_2075)
    obtain ⟨-, y, hy, hy'⟩ := hle_121 f hf.1
    have hτ1 : τ (y.coeff (-(n : ℤ))) = 1 := by rw [← HahnSeries.map_coeff, hy', hm.1]
    have hb := exists_det_difference_representation _ (by rw [hτ1]; exact one_ne_zero)
    have analytic_polynomial_condition_of_special_linear : (y.coeff (-(n : ℤ)) : F) ≠ 0 := fun h => by
      have e : y.coeff (-(n : ℤ)) = 0 := Subtype.ext h
      rw [e, map_zero] at hτ1
      exact zero_ne_one hτ1
    set b : F := (y.coeff (-(n : ℤ)) : F)⁻¹
    have h_ne_zero_128 : b • f.1 ∈ V := by
      rw [Algebra.smul_def]
      exact mul_mem ((h_loc_15536 b).2 hb) f.2
    have hoff : PolynomialLinearAlgebra_1.Field.regular_at_laurent_place j (b • f.1) := fun P hP hz' => by
      rw [Algebra.smul_def]
      exact mul_mem (hP _) (hf.1 P hP hz')
    let f₂ : V := ⟨b • f.1, h_ne_zero_128⟩
    have nor_101 : ∀ m, (Φ (j f₂.1)).coeff m = b * (y.coeff m : F) := fun m => by
      show (Φ (j (b • f.1))).coeff m = _
      rw [co_mul_vec_eq_map_of_real_mul_vec, h_loc_16179 _ y hy m]
    have h_lt_1020 : ∀ m < -(n : ℤ), (Φ (j f₂.1)).coeff m = 0 := fun m hm => by
      rw [nor_101, low hf hy m hm]
      simp
    have h_loc_21247 : (Φ (j f₂.1)).coeff (-(n : ℤ)) = 1 := by
      rw [nor_101]
      exact inv_mul_cancel₀ analytic_polynomial_condition_of_special_linear
    have hne2 : (Φ (j f₂.1)).coeff (-(n : ℤ)) ≠ 0 := h_loc_21247 ▸ one_ne_zero
    have h_loc_9346 : (Φ (j f₂.1)).order = -(n : ℤ) := le_antisymm
      (HahnSeries.order_le_of_coeff_ne_zero hne2)
      ((HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero hne2)).2 h_lt_1020)
    refine ⟨f₂, hoff, h_loc_9346, by rw [HahnSeries.leadingCoeff_eq, h_loc_9346, h_loc_21247], fun form_nonneg_of_mem => ?_⟩
    obtain ⟨h_loc_8203, y₂, hy₂, h_le_5560⟩ := hle_121 f₂ hoff
    have h_loc_17971 : ∀ m, (y₂.coeff m : F) = (Φ (j f₂.1)).coeff m := h_loc_16179 _ _ hy₂
    have hc3 : ∀ m, (j' (ρ f₂)).coeff m = τ (y₂.coeff m) := fun m => by
      rw [← h_le_5560, HahnSeries.map_coeff]
    have h_lt_1073 : ∀ m < -(n : ℤ), (j' (ρ f₂)).coeff m = 0 := fun m hm => by
      rw [hc3, show y₂.coeff m = 0 from Subtype.ext ((h_loc_17971 m).trans (h_lt_1020 m hm)), map_zero]
    have h_loc_22985 : (j' (ρ f₂)).coeff (-(n : ℤ)) = 1 := by
      rw [hc3, show y₂.coeff (-(n : ℤ)) = 1 from Subtype.ext ((h_loc_17971 _).trans h_loc_21247), map_one]
    have h_loc_8920 : (j' (ρ f₂)).coeff (-(n : ℤ)) ≠ 0 := h_loc_22985 ▸ one_ne_zero
    have h_loc_24717 : (j' (ρ f₂)).order = -(n : ℤ) := le_antisymm
      (HahnSeries.order_le_of_coeff_ne_zero h_loc_8920)
      ((HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero h_loc_8920)).2 h_lt_1073)
    have h_loc_23687 : (j f₂.1).order = -(n : ℤ) := (order_map_of_unit_multiplier hΦ _).symm.trans h_loc_9346
    obtain ⟨trace_bound_of_entry_bounds, h_le_6417, -⟩ := sd κ L g j' h_mem_2490 hj' (ρ f₂) n h_loc_8203 h_loc_24717 form_nonneg_of_mem
    obtain ⟨-, h_loc_1026, -⟩ := sd F K g j hg ht f₂.1 n hoff h_loc_23687 form_nonneg_of_mem
    exact ⟨⟨κ, L, inferInstance, inferInstance, inferInstance, ρ, hV, hon, hc, h_mem_2490,
      fun ⟨c', e⟩ => trace_bound_of_entry_bounds (e ▸ isAlgebraic_algebraMap c'), h_le_6417.trans h_loc_1026.symm⟩, hoff,
      by rw [h_loc_23687]; omega⟩

end w_arith.SmoothCurve_1
