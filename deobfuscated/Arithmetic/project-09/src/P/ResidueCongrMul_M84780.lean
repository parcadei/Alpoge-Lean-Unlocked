module
public import P.EvalWeightedHomogeneousScale_M41776

@[expose] public section

noncomputable section
namespace w_arith.V.has_negligible_height
open NumberField Height Module AbcStatement_1 MvPolynomial

section Point
variable {K F : Type} [Field K] [Field F]

private lemma val_eq_hom_of_mem (z : FieldValuedPoint K F) {y : K} (hy : y ∈ z.A) : z.val y = z.φ ⟨y, hy⟩ := by
  unfold FieldValuedPoint.val
  simp [hy]

private lemma place_val_zero (z : FieldValuedPoint K F) : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z (zero_mem z.A)]
  exact map_zero z.φ

private lemma val_100 (z : FieldValuedPoint K F) : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem z (one_mem z.A)]
  exact map_one z.φ

private lemma val_int_cast (z : FieldValuedPoint K F) (a : ℤ) : z.val (a : K) = a := by
  rw [val_eq_hom_of_mem z (intCast_mem z.A a)]
  have : (⟨(a : K), intCast_mem z.A a⟩ : z.A) = (a : z.A) := Subtype.ext (by simp)
  rw [this, map_intCast]

private lemma has_value_at_add (z : FieldValuedPoint K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [val_eq_hom_of_mem z (add_mem hx hy), val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hy, ← map_add]
  rfl

private lemma residue_congr_mul (z : FieldValuedPoint K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [val_eq_hom_of_mem z (mul_mem hx hy), val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hy, ← map_mul]
  rfl

private lemma place_aeval (z : FieldValuedPoint K F) {σ : Type} (e : σ → K) (he : ∀ i, e i ∈ z.A) (f : MvPolynomial σ ℤ) :
    aeval e f ∈ z.A ∧ z.val (aeval e f) = aeval (fun i => z.val (e i)) f := by
  induction f using MvPolynomial.induction_on
  · rename_i a
    rw [aeval_C, aeval_C]
    simp only [algebraMap_int_eq, eq_intCast]
    exact ⟨intCast_mem z.A a, val_int_cast z a⟩
  · rename_i p q hp hq
    simp only [map_add]
    exact ⟨add_mem hp.1 hq.1, by rw [has_value_at_add z hp.1 hq.1, hp.2, hq.2]⟩
  · rename_i p i hp
    simp only [map_mul, aeval_X]
    exact ⟨mul_mem hp.1 (he i), by rw [residue_congr_mul z hp.1 (he i), hp.2]⟩

private lemma specialization_bound_of_alg_size (z : FieldValuedPoint K F) {y : K} (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) :
    z.val y ≠ 0 := by
  intro hz
  have h1 : z.val (y * y⁻¹) = z.val y * z.val y⁻¹ := residue_congr_mul z hy hy'
  rw [mul_inv_cancel₀ h0, hz, zero_mul, val_100] at h1
  exact one_ne_zero h1

end Point

private lemma eval_weighted_scale_nonneg (P : Pair) {F : Type} [Field F] [NumberField F] (z : FieldValuedPoint P.K F) : 0 ≤ eval_weighted_homogeneous_scale P z :=
  div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)

section Family
variable {γ σ L : Type} [CommRing L]

private lemma polynomial_condition_antitone {I J : Ideal (MvPolynomial (γ ⊕ σ) ℤ)} {h : MvPolynomial (γ ⊕ σ) ℤ} {c : γ → L}
    {v : σ → L} (hle : I ≤ J) (blo_104 : polynomial_congruence_mod_ideal J h c v) : polynomial_congruence_mod_ideal I h c v :=
  ⟨fun f hf => blo_104.1 f (hle hf), blo_104.2⟩

private lemma solution_sup_span_of_vanishing {I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)} {h a : MvPolynomial (γ ⊕ σ) ℤ} {c : γ → L}
    {v : σ → L} (hI : polynomial_congruence_mod_ideal I h c v) (ha : aeval (Sum.elim c v) a = 0) :
    polynomial_congruence_mod_ideal (I ⊔ Ideal.span {a}) h c v := by
  refine ⟨fun f hf => ?_, hI.2⟩
  have hle : I ⊔ Ideal.span {a} ≤ RingHom.ker (aeval (Sum.elim c v) : MvPolynomial (γ ⊕ σ) ℤ →ₐ[ℤ] L) :=
    sup_le (fun g hg => RingHom.mem_ker.mpr (hI.1 g hg))
      ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr ha))
  exact RingHom.mem_ker.mp (hle hf)

private lemma ideal_condition_mono {I J : Ideal (MvPolynomial (γ ⊕ σ) ℤ)} {h : MvPolynomial (γ ⊕ σ) ℤ} {s : ℕ}
    (hle : I ≤ J) (hI : ideal_elimination_condition I h s) : ideal_elimination_condition J h s := by
  intro L _ _ c v hon
  exact hI L c v (polynomial_condition_antitone hle hon)

private lemma ideal_lt_sup_span_singleton {I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)} {a : MvPolynomial (γ ⊕ σ) ℤ} (ha : a ∉ I) :
    I < I ⊔ Ideal.span {a} :=
  SetLike.lt_iff_le_and_exists.mpr ⟨le_sup_left, a, Ideal.mem_sup_right (Ideal.mem_span_singleton_self a), ha⟩

end Family

section standard_monomial_relation_1
variable {P : Pair} (𝒰 : Fra_100 P) {𝒟 : Set ℕ} {ε : ℝ}

private lemma finite_cover_of_field_points {γ : Type} {I I₁ I₂ : Ideal (MvPolynomial (γ ⊕ 𝒰.sta_100) ℤ)}
    {h h₁ h₂ : MvPolynomial (γ ⊕ 𝒰.sta_100) ℤ} (G₀ : Finset P.K)
    (hcov : ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint P.K F) (c : γ → F), (∀ g ∈ G₀, g ∈ z.A) →
      polynomial_congruence_mod_ideal I h c (fun i => z.val (𝒰.gen i)) →
        polynomial_congruence_mod_ideal I₁ h₁ c (fun i => z.val (𝒰.gen i)) ∨ polynomial_congruence_mod_ideal I₂ h₂ c (fun i => z.val (𝒰.gen i)))
    (e₁ : 𝒰.standard_monomial_relation_1 𝒟 ε I₁ h₁) (e₂ : 𝒰.standard_monomial_relation_1 𝒟 ε I₂ h₂) : 𝒰.standard_monomial_relation_1 𝒟 ε I h := by
  classical
  obtain ⟨G₁, hG₁⟩ := e₁
  obtain ⟨G₂, hG₂⟩ := e₂
  refine ⟨G₀ ∪ G₁ ∪ G₂, fun d hd => ?_⟩
  obtain ⟨ρ₁, h_le_7006, H₁⟩ := hG₁ d hd
  obtain ⟨ρ₂, h_ne_zero_1154, H₂⟩ := hG₂ d hd
  refine ⟨min ρ₁ ρ₂, lt_min h_le_7006 h_ne_zero_1154, ?_⟩
  intro F _ _ hF z c hG hc hon wed_100
  have hs := eval_weighted_scale_nonneg P z
  have hmono : ∀ ρ', min ρ₁ ρ₂ ≤ ρ' → (∀ j, ht (c j) ≤ ρ' * eval_weighted_homogeneous_scale P z) ∧ 𝒰.coset_condition_genus ε ρ' z := fun ρ' hle =>
    ⟨fun j => (hc j).trans (mul_le_mul_of_nonneg_right hle hs),
      ⟨wed_100.1.trans (mul_le_mul_of_nonneg_right hle hs), wed_100.2⟩⟩
  rcases hcov F z c (fun g hg => hG g (by simp [hg])) hon with h1 | h2
  · have hm := hmono ρ₁ (min_le_left _ _)
    exact H₁ F hF z c (fun g hg => hG g (by simp [hg])) hm.1 h1 hm.2
  · have hm := hmono ρ₂ (min_le_right _ _)
    exact H₂ F hF z c (fun g hg => hG g (by simp [hg])) hm.1 h2 hm.2

private lemma field_point_exclusion_of_cover {γ : Type} {I : Ideal (MvPolynomial (γ ⊕ 𝒰.sta_100) ℤ)}
    {h : MvPolynomial (γ ⊕ 𝒰.sta_100) ℤ} (G₀ : Finset P.K)
    (hno : ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint P.K F) (c : γ → F), (∀ g ∈ G₀, g ∈ z.A) →
      ¬ polynomial_congruence_mod_ideal I h c (fun i => z.val (𝒰.gen i))) : 𝒰.standard_monomial_relation_1 𝒟 ε I h := by
  refine ⟨G₀, fun d _ => ⟨1, one_pos, ?_⟩⟩
  intro F _ _ _ z c hG _ hon _
  exact hno F z c hG hon

private lemma polynomial_condition_zero_1 : 𝒰.absolute_value_distribution_condition 𝒟 ε 0 := by
  intro γ _ I h hdim
  refine field_point_exclusion_of_cover 𝒰 ∅ ?_
  intro F _ _ z c _ hon
  exact hdim F c _ hon Fin.elim0 (algebraicIndependent_empty_type_iff.mpr 
    (algebraMap (IntermediateField.adjoin ℚ (Set.range c)) F).injective)

private lemma number_field_condition_of_succ (hopen : absolute_value_degree_condition 𝒟) (hε : 0 < ε) {s : ℕ} (ih : 𝒰.absolute_value_distribution_condition 𝒟 ε s)
    {γ : Type} [Fintype γ] (h : MvPolynomial (γ ⊕ 𝒰.sta_100) ℤ) (I : Ideal (MvPolynomial (γ ⊕ 𝒰.sta_100) ℤ)) :
    ideal_elimination_condition I h (s + 1) → 𝒰.standard_monomial_relation_1 𝒟 ε I h := by
  classical
  induction I using WellFoundedGT.induction with
  | ind I IH => ?_
  intro hdim
  have h_loc_1743 : ∀ a, a ∉ I → 𝒰.standard_monomial_relation_1 𝒟 ε (I ⊔ Ideal.span {a}) h := fun a ha =>
    IH _ (ideal_lt_sup_span_singleton ha) (ideal_condition_mono le_sup_left hdim)
  by_cases hh : h ∈ I
  · refine field_point_exclusion_of_cover 𝒰 ∅ ?_
    intro F _ _ z c _ hon
    exact hon.2 (hon.1 h hh)
  by_cases hprime : I.IsPrime
  swap
  · have eva_108 : I ≠ ⊤ := fun htop => hh (by rw [htop]; exact Submodule.mem_top)
    obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, a * b ∈ I ∧ a ∉ I ∧ b ∉ I := by
      by_contra hcon
      push Not at hcon
      refine hprime ⟨eva_108, fun {a b} hab' => ?_⟩
      by_contra hn
      push Not at hn
      exact hn.2 (hcon a b hab' hn.1)
    refine finite_cover_of_field_points 𝒰 ∅ ?_ (h_loc_1743 a ha) (h_loc_1743 b hb)
    intro F _ _ z c _ hon
    have h0 := hon.1 _ hab
    rw [map_mul] at h0
    rcases mul_eq_zero.mp h0 with h0 | h0
    · exact Or.inl (solution_sup_span_of_vanishing hon h0)
    · exact Or.inr (solution_sup_span_of_vanishing hon h0)
  by_cases hdom : Dominates_1 I 𝒰.gen
  swap
  · obtain ⟨f, hf⟩ := not_forall.mp hdom
    by_cases hr : rename Sum.inr f ∈ I
    · have eq_zero_of_rat_mul_integral : aeval 𝒰.gen f ≠ 0 := fun h0 => hf (iff_of_true hr h0)
      refine field_point_exclusion_of_cover 𝒰 (Finset.univ.image 𝒰.gen ∪ {(aeval 𝒰.gen f)⁻¹}) ?_
      intro F _ _ z c hG hon
      have wed_100 := place_aeval z 𝒰.gen (fun i => hG _ (by simp)) f
      refine specialization_bound_of_alg_size z wed_100.1 (hG _ (by simp)) eq_zero_of_rat_mul_integral ?_
      rw [wed_100.2]
      have h0 := hon.1 _ hr
      rwa [aeval_rename, Sum.elim_comp_inr] at h0
    · have eq_zero_of_rat_mul_integral : aeval 𝒰.gen f = 0 := not_not.mp fun h0 => hf (iff_of_false hr h0)
      refine finite_cover_of_field_points 𝒰 (Finset.univ.image 𝒰.gen) ?_ (h_loc_1743 _ hr) (h_loc_1743 _ hr)
      intro F _ _ z c hG hon
      refine Or.inl (solution_sup_span_of_vanishing hon ?_)
      have wed_100 := (place_aeval z 𝒰.gen (fun i => hG _ (by simp)) f).2
      rw [eq_zero_of_rat_mul_integral, place_val_zero] at wed_100
      rw [aeval_rename, Sum.elim_comp_inr]
      exact wed_100.symm
  obtain ⟨h', hh', h_loc_16384⟩ := hopen P 𝒰 ε hε s ih γ I h hprime hdom hh hdim
  refine finite_cover_of_field_points 𝒰 ∅ ?_ h_loc_16384 (h_loc_1743 h' hh')
  intro F _ _ z c _ hon
  by_cases h0 : aeval (Sum.elim c fun i => z.val (𝒰.gen i)) h' = 0
  · exact Or.inr (solution_sup_span_of_vanishing hon h0)
  · exact Or.inl ⟨hon.1, h0⟩

end standard_monomial_relation_1

theorem number_field_absolute_value_criterion : uniform_degree_bound_of_absolute_value_degree := by
  intro 𝒟 hopen P 𝒰 ε hε s
  induction s with
  | zero => exact polynomial_condition_zero_1 𝒰
  | succ s ih => exact fun γ _ I h => number_field_condition_of_succ 𝒰 hopen hε ih h I

end w_arith.V.has_negligible_height
