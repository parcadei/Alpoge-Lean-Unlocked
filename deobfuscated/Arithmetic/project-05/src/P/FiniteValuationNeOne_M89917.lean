module
public import P.ExceptionalMono_M93893

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open NumberField IsDedekindDomain Module AbcStatement_1 w_arith.V.EffectiveForm_1 MvPolynomial IntegralPolynomialModules

variable {F : Type} [Field F] [NumberField F]

private lemma finite_valuation_ne_one_2 {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹)).subset fun v wed_100 => ?_
  rcases (show v.valuation F x ≠ 1 from wed_100).lt_or_gt with h | h
  · exact Or.inr (((v.valuation F).one_lt_val_iff (inv_ne_zero hx)).2 (by rwa [inv_inv]))
  · exact Or.inl h

private lemma finsum_le_add_of_cover {α : Type*} {P Q R : α → Prop} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hQ : {x | Q x}.Finite) (hR : {x | R x}.Finite)
    (h : ∀ x, P x → Q x ∨ R x) :
    ∑ᶠ (x) (_ : P x), f x ≤ ∑ᶠ (x) (_ : Q x), f x + ∑ᶠ (x) (_ : R x), f x := by
  classical
  have hP : {x | P x}.Finite := (hQ.union hR).subset h
  change ∑ᶠ x ∈ {x | P x}, f x ≤ ∑ᶠ x ∈ {x | Q x}, f x + ∑ᶠ x ∈ {x | R x}, f x
  rw [finsum_mem_eq_finite_toFinset_sum f hP, finsum_mem_eq_finite_toFinset_sum f hQ,
    finsum_mem_eq_finite_toFinset_sum f hR, ← Finset.sum_union_inter]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => hf x).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => hf x))
  simpa using h x (by simpa using hx)

private lemma finite_exceptional_prime_power_places {N : ℕ} {e : Fin N → F} (he : is_local_equation_pair.admissible_tuple e) :
    {v : HeightOneSpectrum (𝓞 F) | ¬ is_local_equation_pair.PrimePowerLogWindow e v}.Finite := by
  refine ((Set.finite_iUnion fun a => finite_valuation_ne_one_2 (he.2 a)).union
    (Set.finite_iUnion fun a => (Set.toFinite {b | a ≠ b}).biUnion fun b hb =>
      finite_valuation_ne_one_2 (sub_ne_zero.2 (he.1.ne hb)))).subset fun v wed_100 => ?_
  simp only [Set.mem_ofPred_eq, is_local_equation_pair.PrimePowerLogWindow, not_forall, not_and_or] at wed_100
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  grind

private lemma finite_exceptional_pair_places {p q : Finset F} {z w : F} (hz : z ∉ p) (hw : w ∉ q) :
    {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F z ∨ 1 < v.valuation F w ∨
      (∃ a ∈ p, v.valuation F (z - a) < 1) ∨ ∃ b ∈ q, v.valuation F (w - b) < 1}.Finite := by
  refine (((HeightOneSpectrum.Support.finite (𝓞 F) z).union
    (HeightOneSpectrum.Support.finite (𝓞 F) w)).union
    ((p.finite_toSet.biUnion fun a ha => finite_valuation_ne_one_2 (F := F) (x := z - a)
      (sub_ne_zero.2 fun h => hz (h ▸ ha))).union
    (q.finite_toSet.biUnion fun b hb => finite_valuation_ne_one_2 (F := F) (x := w - b)
      (sub_ne_zero.2 fun h => hw (h ▸ hb))))).subset ?_
  rintro v (h | h | ⟨a, ha, h⟩ | ⟨b, hb, h⟩)
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inl (Set.mem_biUnion ha h.ne))
  · exact Or.inr (Or.inr (Set.mem_biUnion hb h.ne))

private lemma pair_place_weight_le {N : ℕ} {p q : Finset F} {e : Fin N → F} (he : is_local_equation_pair.admissible_tuple e)
    {S : Fin 2 → Finset (Fin N)} (h_loc_5334 : ∀ a ∈ S 0, e a ∈ p) (hS₁ : ∀ a ∈ S 1, e a ∈ q)
    {z w : F} (hz : z ∉ p) (hw : w ∉ q) :
    IntegralWeierstrassModels_1.coordinate_family_height S e ![z, w] ≤ number_field_pair_height_1 p q z w + is_local_equation_pair.tuple_size e := by
  rw [IntegralWeierstrassModels_1.coordinate_family_height, number_field_pair_height_1, is_local_equation_pair.tuple_size, ← add_div]
  refine div_le_div_of_nonneg_right (finsum_le_add_of_cover (fun v => Real.log_natCast_nonneg _)
    (finite_exceptional_pair_places hz hw) (finite_exceptional_prime_power_places he) ?_) (Nat.cast_nonneg _)
  rintro v (⟨a, h⟩ | ⟨i, h⟩ | ⟨a, b, hab, h⟩ | ⟨i, a, ha, h⟩)
  · exact Or.inr fun hg => h (hg a).1
  · fin_cases i
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inr fun hg => h.ne ((hg a).2 b hab)
  · fin_cases i
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨e a, h_loc_5334 a ha, h⟩)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨e a, hS₁ a ha, h⟩)))

private lemma aeval_unique_alg_equiv_symm {σ R K : Type} [Unique σ] [CommRing R] [CommRing K]
    [Algebra R K] (t : σ → K) (f : Polynomial R) :
    aeval t ((uniqueAlgEquiv R σ).symm f) = Polynomial.aeval (t default) f := by
  rw [show (uniqueAlgEquiv R σ).symm f = f.toMvPolynomial default from rfl, aeval_toMvPolynomial]

private lemma bounded_unique_alg_equiv_symm {σ : Type} [Unique σ] {B : ℕ} {f : Polynomial ℤ}
    (hf : genus_polynomial_condition_1 B f) : Bounded_1 (2 * B) ((uniqueAlgEquiv ℤ σ).symm f) := by
  have hcoeff : ∀ d, ((uniqueAlgEquiv ℤ σ).symm f).coeff d = f.coeff (d default) :=
    coeff_uniqueAlgEquiv_symm ℤ f
  have habs : ∀ n, (f.coeff n).natAbs ≤ B := fun n => by
    have h := hf.2 n
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  constructor
  · refine Finset.sup_le fun d hd => ?_
    rw [Finsupp.unique_single d, Finsupp.sum_single_index rfl]
    have hd' : f.coeff (d default) ≠ 0 := by rwa [← hcoeff, ← MvPolynomial.mem_support_iff]
    exact (Polynomial.le_natDegree_of_ne_zero hd').trans (hf.1.trans (by omega))
  · rw [Finset.sum_nbij' (fun d => d default) (fun n => Finsupp.single default n)
      (g := fun n => (f.coeff n).natAbs) (t := f.support)
      (fun d hd => by rwa [Polynomial.mem_support_iff, ← hcoeff, ← MvPolynomial.mem_support_iff])
      (fun n hn => by rwa [MvPolynomial.mem_support_iff, hcoeff, Finsupp.single_eq_same,
        ← Polynomial.mem_support_iff])
      (fun d _ => (Finsupp.unique_single d).symm) (fun n _ => Finsupp.single_eq_same)
      (fun d _ => by rw [hcoeff])]
    calc ∑ n ∈ f.support, (f.coeff n).natAbs
        ≤ ∑ n ∈ Finset.range (f.natDegree + 1), (f.coeff n).natAbs :=
          Finset.sum_le_sum_of_subset Polynomial.supp_subset_range_natDegree_succ
      _ ≤ (B + 1) * B := by
          refine (Finset.sum_le_card_nsmul _ _ B fun n _ => habs n).trans ?_
          rw [Finset.card_range, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (by have := hf.1; omega)
      _ ≤ 2 ^ B * 2 ^ B := Nat.mul_le_mul Nat.lt_two_pow_self Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * B) := by rw [← pow_add, two_mul]

private lemma family_height_extended_tuple_le (hT : log_abs_le_height_of_primitive_tuple) {N : ℕ} (e : Fin N → F) (z w : F) :
    is_local_equation_pair.family_height (is_local_equation_pair.extended_coordinate_tuple e ![z, w]) ≤ ∑ a, ht (e a) + ht z + ht w := by
  calc is_local_equation_pair.family_height (is_local_equation_pair.extended_coordinate_tuple e ![z, w])
      ≤ (∑ i, Height.logHeight₁ (is_local_equation_pair.extended_coordinate_tuple e ![z, w] i)) / finrank ℚ F :=
        div_le_div_of_nonneg_right (hT F _ _) (Nat.cast_nonneg _)
    _ = ∑ i, ht (is_local_equation_pair.extended_coordinate_tuple e ![z, w] i) := by rw [Finset.sum_div]; rfl
    _ = ∑ a, ht (e a) + ht z + ht w := by
        rw [Fin.sum_univ_succ]
        simp only [is_local_equation_pair.extended_coordinate_tuple, Fin.cons_zero, Fin.cons_succ, height_singleton_le, zero_add]
        rw [Fin.sum_univ_add]
        simp [Fin.sum_univ_two, add_assoc]

theorem number_field_finset_condition_5 : finite_field_data_condition := by
  intro G G' hL hT h_loc_24408 hMin abc_polynomial_bound hIn g F _ _ p q hF hp hq hp0 tan_101 hpg h_loc_9598 hph h_le_3097 z hz w hw
  classical
  have hG := hL.1
  set s := p ∪ q with hs
  let e : Fin s.card → F := fun a => (s.equivFin.symm a : F)
  have h_inj_139 : Function.Injective e := fun a b h => s.equivFin.symm.injective (Subtype.ext h)
  have he_eq : ∀ x (hx : x ∈ s), e (s.equivFin ⟨x, hx⟩) = x := by simp [e]
  have hframe : is_local_equation_pair.admissible_tuple e := ⟨h_inj_139, fun a h => by
    have := (s.equivFin.symm a).2
    simp only [e] at h
    rw [h, hs, Finset.mem_union] at this
    exact this.elim hp0 tan_101⟩
  have h_le_4942 : ∀ a, ht (e a) ≤ g := fun a =>
    (Finset.mem_union.1 (s.equivFin.symm a).2).elim (hph _) (h_le_3097 _)
  have hN : s.card ≤ 2 * g := (Finset.card_union_le p q).trans (by omega)
  let P : Ideal (MvPolynomial (Fin s.card) ℚ) :=
    RingHom.ker (aeval e : MvPolynomial (Fin s.card) ℚ →ₐ[ℚ] F)
  have hP : is_local_equation_pair.rational_ideal_condition P := ⟨RingHom.ker_isPrime _,
    fun a => by simp [P, RingHom.mem_ker, hframe.2 a],
    fun a b hab => by simp [P, RingHom.mem_ker, sub_eq_zero, h_inj_139.ne hab]⟩
  have hcard : ∀ t ⊆ s, (Finset.univ.filter fun a => e a ∈ t).card = t.card := by
    intro t ht
    rw [← Finset.card_image_of_injective _ h_inj_139]
    congr 1
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha, hax⟩ => hax ▸ ha,
      fun hx => ⟨_, (he_eq x (ht hx)).symm ▸ hx, he_eq x (ht hx)⟩⟩
  let S : Fin 2 → Finset (Fin s.card) :=
    ![Finset.univ.filter fun a => e a ∈ p, Finset.univ.filter fun a => e a ∈ q]
  have hS : ∀ i, (S i).Nonempty := by
    rw [Fin.forall_fin_two]
    exact ⟨Finset.card_pos.1 ((hcard p Finset.subset_union_left).symm ▸ hp.card_pos),
      Finset.card_pos.1 ((hcard q Finset.subset_union_right).symm ▸ hq.card_pos)⟩
  set g₁ := 2 * g + 2 + 2 * G g with hg₁
  have hbasis : ideal_coordinate_condition g₁ P (Fin.elim0 : Fin 0 → Fin s.card) := by
    refine ⟨fun r hr => ?_, fun a => ?_⟩
    · rw [r.eq_C_of_isEmpty] at hr ⊢
      have h : r.coeff 0 = 0 := by simpa [P, RingHom.mem_ker] using hr
      simp [h]
    obtain ⟨f, c, hc, hfB, hfc⟩ := hMin g F (e a) hF.1 (h_le_4942 a)
    have hf : Polynomial.aeval (e a) f = 0 := by
      rw [← Polynomial.aeval_map_algebraMap ℚ, algebraMap_int_eq, hfc, map_mul,
        minpoly.aeval, mul_zero]
    refine ⟨(uniqueAlgEquiv ℤ _).symm f, fun h0 => ?_, ?_, ?_⟩
    · have h : f = 0 := (uniqueAlgEquiv ℤ _).symm.injective (h0.trans (map_zero _).symm)
      rw [h, Polynomial.map_zero, eq_comm, mul_eq_zero, Polynomial.C_eq_zero] at hfc
      exact hfc.elim hc (minpoly.ne_zero (Algebra.IsIntegral.isIntegral _))
    · have hb := bounded_unique_alg_equiv_symm (σ := Option (Fin 0)) hfB
      exact ⟨hb.1.trans (by omega), hb.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
    · rw [RingHom.mem_ker, aeval_unique_alg_equiv_symm]
      change aeval e (Polynomial.aeval (X a) f) = 0
      have h := Polynomial.aeval_algHom_apply
        ((aeval e : MvPolynomial (Fin s.card) ℚ →ₐ[ℚ] F).restrictScalars ℤ) (X a) f
      rw [AlgHom.coe_restrictScalars', aeval_X, hf] at h
      exact h.symm
  have hx : ∀ i, ∀ a ∈ S i, ![z, w] i ≠ e a := by
    rw [Fin.forall_fin_two]
    refine ⟨fun a ha h => hz ?_, fun a ha h => hw ?_⟩ <;>
      simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_filter,
        Finset.mem_univ, true_and] at ha h <;> rwa [h]
  have hg1 : g ≤ G^[1] g := hG.le_iterate_of_growth 1 g
  have h_loc_11694 : 2 ≤ G^[1] g := by have := hG.add_two_le_majorant_1 g; simp only [Function.iterate_one]; omega
  have h2g : 2 * g ≤ G^[2] g := hG.mat_101 h_loc_11694 hg1
  have hg0 : 2 * g + 2 ≤ G^[3] g := hG.lev_100 h2g (hG.up h_loc_11694 (by norm_num : 1 ≤ 2))
  have h_le_1022 : 2 * G g ≤ G^[2] g := hG.mat_101 h_loc_11694 le_rfl
  have h_le_1739 : g₁ ≤ G^[4] g := hG.lev_100 hg0 (hG.up h_le_1022 (by norm_num : 2 ≤ 3))
  rcases hIn g₁ s.card 2 0 P Fin.elim0 (by omega) hP hbasis S hS F e ![z, w]
    (fun r hr => RingHom.mem_ker.1 hr) hframe hx with hE | key
  · left
    have happ : Fin.append (e ∘ (Fin.elim0 : Fin 0 → Fin s.card)) ![z, w] = ![z, w] := by
      funext i
      fin_cases i <;> rfl
    rw [happ] at hE
    exact exceptional_mono_1 hE (hL.le (hG.apply_le_iterate_succ h_le_1739) (by norm_num))
  right
  have hg₀ : s.card ≤ 2 * g + 2 := by omega
  have h_le_2384 : ∀ a, ht (e a) ≤ ((2 * g + 2 : ℕ) : ℝ) := fun a =>
    (h_le_4942 a).trans (by exact_mod_cast (by omega : g ≤ 2 * g + 2))
  have h₁ := abc_polynomial_bound (2 * g + 2) F s.card e (S 0) hg₀ h_le_2384 h_inj_139.injOn z (hx 0)
  have h₂ := abc_polynomial_bound (2 * g + 2) F s.card e (S 1) hg₀ h_le_2384 h_inj_139.injOn w (hx 1)
  have h_loc_18314 := pair_place_weight_le hframe (S := S) (by simp [S]) (by simp [S]) hz hw
  have lie_weight_generator : ∑ a, ht (e a) ≤ 2 * g * g := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun a _ => h_le_4942 a).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (Nat.cast_nonneg _)
  have h_le_6759 : 0 ≤ ∑ a, ht (e a) := Finset.sum_nonneg fun a _ => ht_nonneg_of_number_field _
  have hε : 1 / ((g₁ : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : g + 1 ≤ g₁ + 1))
  have hδ₀ : 0 ≤ 1 / ((g₁ : ℝ) + 1) := by positivity
  have hδ₁ : 1 / ((g₁ : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)]
  have hδ : 1 / ((g₁ : ℝ) + 1) * is_local_equation_pair.family_height (is_local_equation_pair.extended_coordinate_tuple e ![z, w]) ≤
      2 * g * g + 1 / ((g : ℝ) + 1) * ht z + 1 / ((g : ℝ) + 1) * ht w := by
    have a₁ := mul_le_mul_of_nonneg_left (family_height_extended_tuple_le hT e z w) hδ₀
    have a₂ := mul_le_of_le_one_left h_le_6759 hδ₁
    have a₃ := mul_le_mul_of_nonneg_right hε (ht_nonneg_of_number_field z)
    have a₄ := mul_le_mul_of_nonneg_right hε (ht_nonneg_of_number_field w)
    rw [mul_add, mul_add] at a₁
    linarith
  let Y : Finset F := Finset.univ.image e ∪
    (Finset.univ ×ˢ Finset.univ).image fun norm_bound_operator_action : Fin s.card × Fin s.card => e norm_bound_operator_action.1 - e norm_bound_operator_action.2
  have hY : ∀ y ∈ Y, ht y ≤ 2 * (g : ℝ) + 1 := by
    intro y hy
    simp only [Y, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      and_self, true_and, Prod.exists] at hy
    rcases hy with ⟨a, rfl⟩ | ⟨a, b, rfl⟩
    · linarith [h_le_4942 a, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    · linarith [height_sub_le_1 (e a) (e b), h_le_4942 a, h_le_4942 b, Real.log_two_lt_d9]
  obtain ⟨T, h_loc_15221, h_lt_1271⟩ := h_loc_24408 F Y _ hY
  have h_exists_169 : Y.card ≤ 2 * g + 2 * g * (2 * g) := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact Finset.card_image_le.trans (by simpa using hN)
    · exact Finset.card_image_le.trans (by simpa using Nat.mul_le_mul hN hN)
  have h_loc_9509 : is_local_equation_pair.tuple_size e ≤ 2 * ((2 * g + 2 * g * (2 * g) : ℕ) : ℝ) * (2 * g + 1) := by
    have hsub : {v | ¬ is_local_equation_pair.PrimePowerLogWindow e v} ⊆ (T : Set (HeightOneSpectrum (𝓞 F))) := by
      intro v wed_100
      by_contra h_loc_17048
      refine wed_100 fun a => ⟨h_lt_1271 v h_loc_17048 _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem e (Finset.mem_univ a))) (hframe.2 a), fun b hab => h_lt_1271 v h_loc_17048 _
          (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(a, b), Finset.mem_univ _, rfl⟩))
          (sub_ne_zero.2 (h_inj_139.ne hab))⟩
    refine le_trans ?_ (h_loc_15221.trans ?_)
    · rw [is_local_equation_pair.tuple_size, finite_prime_weight]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      change ∑ᶠ v ∈ {v | ¬ is_local_equation_pair.PrimePowerLogWindow e v}, _ ≤ _
      rw [finsum_mem_eq_finite_toFinset_sum _ (T.finite_toSet.subset hsub)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (by simpa using hsub)
        fun v _ _ => Real.log_natCast_nonneg _
    · have h_loc_19035 : (Y.card : ℝ) ≤ ((2 * g + 2 * g * (2 * g) : ℕ) : ℝ) := by exact_mod_cast h_exists_169
      have : (0 : ℝ) ≤ 2 * g + 1 := by positivity
      nlinarith
  have hdisc : (G (g₁ + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      G (g₁ + g) * (1 + g) := by
    have h₀ : 0 ≤ Real.log |(discr F : ℝ)| := by
      rw [← Int.cast_abs]
      exact Real.log_intCast_nonneg _
    have exh_100 : Real.log |(discr F : ℝ)| ≤ g := by
      refine (Real.log_le_self (abs_nonneg _)).trans ?_
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast hF.2
    exact mul_le_mul (by exact_mod_cast hG.1 (by have := hF.1; omega)) (by linarith)
      (by linarith) (Nat.cast_nonneg _)
  have hgg : 2 * g * g ≤ G^[3] g := hG.mat_101 h2g (hG.up hg1 (by norm_num : 1 ≤ 2))
  have h_le_3530 : 2 * g + 2 * g * (2 * g) ≤ G^[4] g :=
    hG.lev_100 (hG.up h2g (by norm_num : 2 ≤ 3)) (hG.mat_101 h2g h2g)
  have h_le_247 : 2 * (2 * g + 2 * g * (2 * g)) ≤ G^[5] g :=
    hG.mat_101 (hG.up h_loc_11694 (by norm_num : 1 ≤ 4)) h_le_3530
  have h_mem_1141 : 2 * g + 1 ≤ G^[3] g :=
    hG.lev_100 h2g (hG.up (le_trans (by norm_num) h_loc_11694) (by norm_num : 1 ≤ 2))
  have h_le_422 : G (g₁ + g) ≤ G^[6] g :=
    hG.apply_le_iterate_succ (hG.lev_100 h_le_1739 (hG.up hg1 (by norm_num : 1 ≤ 4)))
  have h_loc_19801 : 1 + g ≤ G^[2] g := hG.lev_100 (le_trans (by norm_num) h_loc_11694) hg1
  have hK : 2 * (2 * g + 2 * g * (2 * g)) * (2 * g + 1) + 2 * g * g + G (g₁ + g) * (1 + g) +
      2 * G (2 * g + 2) ≤ G' g :=
    hL.le (hG.lev_100 (hG.lev_100 (hG.lev_100
      (hG.mat_101 h_le_247 (hG.up h_mem_1141 (by norm_num : 3 ≤ 5))) (hG.up hgg (by norm_num : 3 ≤ 6)))
      (hG.mat_101 h_le_422 (hG.up h_loc_19801 (by norm_num : 2 ≤ 6))))
      (hG.up (hG.mat_101 (hG.up h_loc_11694 (by norm_num : 1 ≤ 4)) (hG.apply_le_iterate_succ hg0))
        (by norm_num : 5 ≤ 8))) (by norm_num)
  have hK' : 2 * ((2 * g + 2 * g * (2 * g) : ℕ) : ℝ) * (2 * g + 1) + 2 * g * g +
      G (g₁ + g) * (1 + g) + 2 * G (2 * g + 2) ≤ G' g := by exact_mod_cast hK
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at key
  simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, hcard p Finset.subset_union_left,
    hcard q Finset.subset_union_right] at h₁ h₂ key
  linarith

end Corollaries_1.NumberFieldPolynomials_4
