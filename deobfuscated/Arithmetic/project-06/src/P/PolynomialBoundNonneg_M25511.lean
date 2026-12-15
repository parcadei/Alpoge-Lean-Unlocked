import P.ExistsGluedResidueData_M36312
import P.NumberFieldIndependenceConditionHolds_M24622

noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPolynomial_8
open NumberField Module MvPolynomial Finset w_arith.AllDegreesForm_1

section NormalizedMomentBounds
variable {R : Type} [CommRing R] {r : ℕ}

theorem zero_polynomial_coeff (κ : Fin r →₀ ℕ) : (0 : MvPolynomial (Fin r) R).coeff κ = 0 := by simp

theorem coeff_add' (κ : Fin r →₀ ℕ) (f g : MvPolynomial (Fin r) R) :
    (f + g).coeff κ = f.coeff κ + g.coeff κ := by simp

theorem coeff_sub_1 (κ : Fin r →₀ ℕ) (f g : MvPolynomial (Fin r) R) :
    (f - g).coeff κ = f.coeff κ - g.coeff κ := by simp

theorem polynomial_congruence_refl (m : ℕ) (f : MvPolynomial (Fin r) R) : polynomial_congruence m f f := fun _ _ => rfl

theorem polynomial_congruence_symm {m : ℕ} {f g : MvPolynomial (Fin r) R} (h : polynomial_congruence m f g) : polynomial_congruence m g f :=
  fun κ hκ => (h κ hκ).symm

theorem polynomial_congruence_trans {m : ℕ} {f g k : MvPolynomial (Fin r) R} (h : polynomial_congruence m f g)
    (h' : polynomial_congruence m g k) : polynomial_congruence m f k :=
  fun κ hκ => (h κ hκ).trans (h' κ hκ)

theorem polynomial_congruence_add {m : ℕ} {f f' g g' : MvPolynomial (Fin r) R} (hf : polynomial_congruence m f f')
    (hg : polynomial_congruence m g g') : polynomial_congruence m (f + g) (f' + g') := by
  intro κ hκ; rw [coeff_add', coeff_add', hf κ hκ, hg κ hκ]

theorem polynomial_congruence_mul {m : ℕ} {f f' g g' : MvPolynomial (Fin r) R} (hf : polynomial_congruence m f f')
    (hg : polynomial_congruence m g g') : polynomial_congruence m (f * g) (f' * g') := by
  intro κ hκ
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have h1 : x.1.degree ≤ κ.degree := by rw [← hx]; exact Finsupp.degree_mono le_self_add
  have h2 : x.2.degree ≤ κ.degree := by rw [← hx]; exact Finsupp.degree_mono le_add_self
  rw [hf _ (lt_of_le_of_lt h1 hκ), hg _ (lt_of_le_of_lt h2 hκ)]

theorem polynomial_congruence_pow {m : ℕ} {f f' : MvPolynomial (Fin r) R} (hf : polynomial_congruence m f f') (k : ℕ) :
    polynomial_congruence m (f ^ k) (f' ^ k) := by
  induction k with
  | zero => exact polynomial_congruence_refl m 1
  | succ k ih => rw [pow_succ, pow_succ]; exact polynomial_congruence_mul ih hf

theorem polynomial_congruence_prod {m : ℕ} {ι : Type} (s : Finset ι) {f f' : ι → MvPolynomial (Fin r) R}
    (hf : ∀ i ∈ s, polynomial_congruence m (f i) (f' i)) : polynomial_congruence m (∏ i ∈ s, f i) (∏ i ∈ s, f' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact polynomial_congruence_refl m 1
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact polynomial_congruence_mul (hf a (mem_insert_self a s)) (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem polynomial_congruence_aeval {r' : ℕ} {m : ℕ} {u v : Fin r' → MvPolynomial (Fin r) R}
    (h : ∀ i, polynomial_congruence m (u i) (v i)) (η : MvPolynomial (Fin r') R) :
    polynomial_congruence m (aeval u η) (aeval v η) := by
  induction η using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C]; exact polynomial_congruence_refl m _
  | add p q hp hq => rw [map_add, map_add]; exact polynomial_congruence_add hp hq
  | mul_X p n hp => rw [map_mul, map_mul, aeval_X, aeval_X]; exact polynomial_congruence_mul hp (h n)

theorem order_bound_mul_at_zero {a b : ℕ} {f g : MvPolynomial (Fin r) R} (hf : polynomial_congruence a f 0)
    (hg : polynomial_congruence b g 0) : polynomial_congruence (a + b) (f * g) 0 := by
  intro κ hκ
  rw [coeff_mul, zero_polynomial_coeff]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have exists_weighted_homogeneous_monic_relation : x.1.degree + x.2.degree = κ.degree := by rw [← hx, map_add]
  rcases lt_or_ge x.1.degree a with h1 | h1
  · rw [hf _ h1, zero_polynomial_coeff, zero_mul]
  · rw [hg _ (by omega), zero_polynomial_coeff, mul_zero]

theorem polynomial_congruence_zero_mono {a b : ℕ} {f : MvPolynomial (Fin r) R} (hf : polynomial_congruence a f 0)
    (hab : b ≤ a) : polynomial_congruence b f 0 :=
  fun κ hκ => hf κ (lt_of_lt_of_le hκ hab)

theorem polynomial_congruence_iff_sub {m : ℕ} {f g : MvPolynomial (Fin r) R} :
    polynomial_congruence m f g ↔ polynomial_congruence m (f - g) 0 := by
  constructor
  · intro h κ hκ; rw [coeff_sub_1, h κ hκ, sub_self, zero_polynomial_coeff]
  · intro h κ hκ; have := h κ hκ; rw [coeff_sub_1, zero_polynomial_coeff, sub_eq_zero] at this; exact this

theorem aeval_congruent_zero_1 {r' m : ℕ} {Φ : Fin r' → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {f : MvPolynomial (Fin r') R} (hf : polynomial_congruence m f 0) :
    polynomial_congruence m (aeval Φ f) 0 := by
  classical
  have h1 : ∀ i, polynomial_congruence 1 (Φ i) 0 := by
    intro i κ hκ
    have : κ = 0 := (Finsupp.degree_eq_zero_iff κ).1 (by omega)
    rw [this, ← constantCoeff_eq, hΦ i, zero_polynomial_coeff]
  have ten_101 : ∀ i k, polynomial_congruence k (Φ i ^ k) 0 := by
    intro i k
    induction k with
    | zero => intro κ hκ; omega
    | succ k ih => rw [pow_succ]; exact order_bound_mul_at_zero ih (h1 i)
  have height_bound_prod : ∀ (κ : Fin r' →₀ ℕ) (s : Finset (Fin r')),
      polynomial_congruence (∑ i ∈ s, κ i) (∏ i ∈ s, Φ i ^ κ i) 0 := by
    intro κ s
    induction s using Finset.induction_on with
    | empty => intro κ' hκ'; simp at hκ'
    | insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha]; exact order_bound_mul_at_zero (ten_101 a (κ a)) ih
  rw [as_sum f, map_sum]
  have hsum : ∀ (t : Finset (Fin r' →₀ ℕ)),
      (∀ κ ∈ t, polynomial_congruence m (aeval Φ (monomial κ (f.coeff κ))) 0) →
      polynomial_congruence m (∑ κ ∈ t, aeval Φ (monomial κ (f.coeff κ))) 0 := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => intro κ _; rw [sum_empty]
    | insert a t ha ih =>
      rw [sum_insert ha]
      have := polynomial_congruence_add (ht a (mem_insert_self a t)) (ih fun κ hκ => ht κ (mem_insert_of_mem hκ))
      rwa [add_zero] at this
  refine hsum _ fun κ hκ => ?_
  have exists_weighted_homogeneous_monic_relation : m ≤ κ.degree := by
    by_contra hlt
    exact (mem_support_iff.1 hκ) (by rw [hf κ (by omega), zero_polynomial_coeff])
  rw [aeval_monomial, Finsupp.prod]
  intro ν hν
  rw [algebraMap_eq, coeff_C_mul, height_bound_prod κ κ.support ν (by rw [← Finsupp.degree_apply]; omega)]
  simp

theorem polynomial_congruence_aeval_1 {r' m : ℕ} {Φ : Fin r' → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {f g : MvPolynomial (Fin r') R} (h : polynomial_congruence m f g) :
    polynomial_congruence m (aeval Φ f) (aeval Φ g) := by
  rw [polynomial_congruence_iff_sub, ← map_sub]; exact aeval_congruent_zero_1 hΦ (polynomial_congruence_iff_sub.1 h)

theorem polynomial_congruence_map {S : Type} [CommRing S] (φ : R →+* S) {m : ℕ}
    {f g : MvPolynomial (Fin r) R} (h : polynomial_congruence m f g) : polynomial_congruence m (map φ f) (map φ g) := by
  intro κ hκ; rw [coeff_map, coeff_map, h κ hκ]

theorem pointed_extension_power_series_relation {S : Type} [CommRing S] (φ : R →+* S) {r' : ℕ}
    (Φ : Fin r' → MvPolynomial (Fin r) R) (η : MvPolynomial (Fin r') R) :
    map φ (aeval Φ η) = aeval (fun i => map φ (Φ i)) (map φ η) := by
  rw [aeval_eq_bind₁, aeval_eq_bind₁, map_bind₁]

theorem polynomial_condition_map {S : Type} [CommRing S] (φ : R →+* S) {m : ℕ}
    {Φ G : Fin r → MvPolynomial (Fin r) R} (h : mutual_substitution_inverse_mod_order m Φ G) :
    mutual_substitution_inverse_mod_order m (fun i => map φ (Φ i)) (fun i => map φ (G i)) := by
  refine ⟨fun i => ⟨by rw [constantCoeff_map, (h.1 i).1, map_zero],
    by rw [constantCoeff_map, (h.1 i).2, map_zero]⟩, fun η => ⟨?_, ?_⟩⟩
  · have hX : ∀ i, polynomial_congruence m (aeval (fun i => map φ (Φ i)) (map φ (G i))) (X i) := by
      intro i
      have := polynomial_congruence_map φ (h.2 (X i)).1
      rwa [aeval_X, pointed_extension_power_series_relation, map_X] at this
    induction η using MvPolynomial.induction_on with
    | C a => simp only [aeval_C, algebraMap_eq]; exact polynomial_congruence_refl m _
    | add p q hp hq => rw [map_add, map_add]; exact polynomial_congruence_add hp hq
    | mul_X p n hp => rw [map_mul, map_mul, aeval_X]; exact polynomial_congruence_mul hp (hX n)
  · have hX : ∀ i, polynomial_congruence m (aeval (fun i => map φ (G i)) (map φ (Φ i))) (X i) := by
      intro i
      have := polynomial_congruence_map φ (h.2 (X i)).2
      rwa [aeval_X, pointed_extension_power_series_relation, map_X] at this
    induction η using MvPolynomial.induction_on with
    | C a => simp only [aeval_C, algebraMap_eq]; exact polynomial_congruence_refl m _
    | add p q hp hq => rw [map_add, map_add]; exact polynomial_congruence_add hp hq
    | mul_X p n hp => rw [map_mul, map_mul, aeval_X]; exact polynomial_congruence_mul hp (hX n)

end NormalizedMomentBounds

section CommonModulusApproximation_1
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

theorem house_le_of_embeddings (x : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B := by
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h φ

theorem house_le_of_forall_place_le (x : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  refine house_le_of_embeddings x ((apply_nonneg w x).trans (h w)) fun φ => ?_
  rw [← InfinitePlace.apply]
  exact h _

theorem infinite_place_apply_le_house_1 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply]
  exact norm_embedding_le_house x _

theorem house_zero_3 : house (0 : F) = 0 := by simp [house]

theorem house_neg_2 (x : F) : house (-x) = house x := by simp [house]

theorem house_one_le : house (1 : F) ≤ 1 :=
  house_le_of_embeddings 1 zero_le_one fun φ => by simp

theorem house_int_cast_le_1 (M : ℤ) : house (M : F) ≤ |(M : ℝ)| :=
  house_le_of_embeddings _ (abs_nonneg _) fun φ => by rw [map_intCast, Complex.norm_intCast]

theorem exists_integer_house_approx (γ : 𝓞 F) (hγ : γ ≠ 0) (x : F) :
    ∃ z : 𝓞 F, house (x - (γ : F) * (z : F)) ≤ degree_exponential_bound F * house (γ : F) := by
  have hu' : (γ : F) ≠ 0 := by exact_mod_cast hγ
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (γ : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hu'
  have hN : ∀ w : InfinitePlace F, 0 < w (γ : F) := fun w => w.pos_iff.mpr hu'
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, w (γ : F) ^ w.mult := by
    rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
  obtain ⟨v, wed_100, h_loc_8553⟩ :=
    number_field_independence_condition_holds F I (fun w => w (γ : F)) hI0 hN hnorm (mixedEmbedding F x)
  obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp wed_100
  have hμ : 0 ≤ degree_exponential_bound F := by unfold degree_exponential_bound; positivity
  refine ⟨c, house_le_of_forall_place_le _ fun w => ?_⟩
  have h := h_loc_8553 w
  rw [← map_sub, mixedEmbedding.normAtPlace_apply] at h
  have h3 : w (x - (γ : F) * (c : F)) ≤ degree_exponential_bound F * w (γ : F) := by
    simpa [Algebra.smul_def, mul_comm] using h
  exact h3.trans (mul_le_mul_of_nonneg_left (infinite_place_apply_le_house_1 w _) hμ)

def multiindices_coord_lt (r m : ℕ) : Finset (Fin r →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin r => range m).image Finsupp.equivFunOnFinite.symm

theorem mem_degree_box_of_degree_lt {m : ℕ} {κ : Fin r →₀ ℕ} (h : κ.degree < m) : κ ∈ multiindices_coord_lt r m := by
  refine mem_image.2 ⟨⇑κ, Fintype.mem_piFinset.2 fun i =>
    mem_range.2 (lt_of_le_of_lt (Finsupp.le_degree i κ) h), ?_⟩
  ext i; simp

theorem card_degree_box_le (m : ℕ) : ((multiindices_coord_lt r m).card : ℝ) ≤ (m : ℝ) ^ r := by
  have h := card_image_le (s := Fintype.piFinset fun _ : Fin r => range m)
    (f := Finsupp.equivFunOnFinite.symm)
  rw [Fintype.card_piFinset] at h
  simp only [card_range, prod_const, card_univ, Fintype.card_fin] at h
  exact_mod_cast h

theorem card_le_pow_of_degree_lt {m : ℕ} (s : Finset (Fin r →₀ ℕ))
    (hs : ∀ κ ∈ s, κ.degree < m) : (s.card : ℝ) ≤ (m : ℝ) ^ r :=
  le_trans (by exact_mod_cast card_le_card fun κ hκ => mem_degree_box_of_degree_lt (hs κ hκ)) (card_degree_box_le m)

theorem weighted_height_eq_sum (ℓ : ℝ) {η : MvPolynomial (Fin r) F}
    {S : Finset (Fin r →₀ ℕ)} (hS : η.support ⊆ S) :
    weighted_polynomial_height ℓ η = ∑ μ ∈ S, house (η.coeff μ) * Real.exp (ℓ * μ.degree) := by
  unfold weighted_polynomial_height
  refine Finset.sum_subset hS fun μ _ hμ => ?_
  rw [notMem_support_iff.1 hμ, house_zero_3, zero_mul]

theorem polynomial_bound_nonneg_1 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : 0 ≤ weighted_polynomial_height ℓ η :=
  sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le

theorem weighted_coefficient_bound (ℓ : ℝ) (η : MvPolynomial (Fin r) F) (κ : Fin r →₀ ℕ) :
    house (η.coeff κ) * Real.exp (ℓ * κ.degree) ≤ weighted_polynomial_height ℓ η := by
  classical
  rw [weighted_height_eq_sum ℓ (subset_union_left : η.support ⊆ η.support ∪ {κ})]
  exact single_le_sum (f := fun μ => house (η.coeff μ) * Real.exp (ℓ * μ.degree))
    (fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le)
    (mem_union_right _ (mem_singleton_self κ))

theorem weighted_height_add_le (ℓ : ℝ) (f g : MvPolynomial (Fin r) F) :
    weighted_polynomial_height ℓ (f + g) ≤ weighted_polynomial_height ℓ f + weighted_polynomial_height ℓ g := by
  classical
  rw [weighted_height_eq_sum ℓ (support_add : (f + g).support ⊆ f.support ∪ g.support),
    weighted_height_eq_sum ℓ (subset_union_left : f.support ⊆ f.support ∪ g.support),
    weighted_height_eq_sum ℓ (subset_union_right : g.support ⊆ f.support ∪ g.support),
    ← sum_add_distrib]
  refine sum_le_sum fun μ _ => ?_
  rw [coeff_add', ← add_mul]
  exact mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le

theorem weighted_height_neg (ℓ : ℝ) (f : MvPolynomial (Fin r) F) : weighted_polynomial_height ℓ (-f) = weighted_polynomial_height ℓ f := by
  unfold weighted_polynomial_height
  rw [support_neg]
  refine sum_congr rfl fun μ _ => ?_
  rw [coeff_neg, house_neg_2]

theorem weighted_height_sub_le (ℓ : ℝ) (f g : MvPolynomial (Fin r) F) :
    weighted_polynomial_height ℓ (f - g) ≤ weighted_polynomial_height ℓ f + weighted_polynomial_height ℓ g := by
  rw [sub_eq_add_neg, ← weighted_height_neg ℓ g]; exact weighted_height_add_le ℓ f (-g)

theorem weighted_norm_sum_le_sum (ℓ : ℝ) {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    weighted_polynomial_height ℓ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, weighted_polynomial_height ℓ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weighted_polynomial_height]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (weighted_height_add_le ℓ _ _).trans (add_le_add le_rfl ih)

theorem weighted_height_monomial_le (ℓ : ℝ) (κ : Fin r →₀ ℕ) (c : F) :
    weighted_polynomial_height ℓ (monomial κ c) ≤ house c * Real.exp (ℓ * κ.degree) := by
  classical
  rw [weighted_height_eq_sum ℓ (support_monomial_subset : (monomial κ c).support ⊆ {κ}),
    sum_singleton]
  simp

theorem weighted_height_constant_le_house (ℓ : ℝ) (c : F) : weighted_polynomial_height ℓ (C c : MvPolynomial (Fin r) F) ≤ house c := by
  have h := weighted_height_monomial_le (r := r) ℓ 0 c
  rwa [map_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h

theorem weighted_norm_mul_le_1 (ℓ : ℝ) (f g : MvPolynomial (Fin r) F) :
    weighted_polynomial_height ℓ (f * g) ≤ weighted_polynomial_height ℓ f * weighted_polynomial_height ℓ g := by
  classical
  have hfg : f * g = ∑ p ∈ f.support, ∑ q ∈ g.support,
      monomial (p + q) (f.coeff p * g.coeff q) := by
    conv_lhs => rw [as_sum f, as_sum g]
    rw [sum_mul_sum]
    simp only [monomial_mul_monomial]
  have hpq : ∀ p q, weighted_polynomial_height ℓ (monomial (p + q) (f.coeff p * g.coeff q)) ≤
      house (f.coeff p) * Real.exp (ℓ * p.degree) *
        (house (g.coeff q) * Real.exp (ℓ * q.degree)) := by
    intro p q
    refine (weighted_height_monomial_le _ _ _).trans ?_
    rw [map_add, Nat.cast_add, mul_add, Real.exp_add]
    calc house (f.coeff p * g.coeff q) * (Real.exp (ℓ * p.degree) * Real.exp (ℓ * q.degree))
        ≤ house (f.coeff p) * house (g.coeff q) *
            (Real.exp (ℓ * p.degree) * Real.exp (ℓ * q.degree)) :=
          mul_le_mul_of_nonneg_right (house_mul_le _ _) (by positivity)
      _ = _ := by ring
  rw [hfg]
  calc _ ≤ ∑ p ∈ f.support, ∑ q ∈ g.support, house (f.coeff p) * Real.exp (ℓ * p.degree) *
        (house (g.coeff q) * Real.exp (ℓ * q.degree)) :=
        (weighted_norm_sum_le_sum _ _ _).trans (sum_le_sum fun p _ =>
          (weighted_norm_sum_le_sum _ _ _).trans (sum_le_sum fun q _ => hpq p q))
    _ = weighted_polynomial_height ℓ f * weighted_polynomial_height ℓ g := by rw [weighted_polynomial_height, weighted_polynomial_height, sum_mul_sum]

theorem weighted_height_one_le (ℓ : ℝ) : weighted_polynomial_height ℓ (1 : MvPolynomial (Fin r) F) ≤ 1 := by
  rw [← C_1]; exact (weighted_height_constant_le_house ℓ 1).trans house_one_le

theorem polynomial_norm_pow_le_1 (ℓ : ℝ) (f : MvPolynomial (Fin r) F) (k : ℕ) :
    weighted_polynomial_height ℓ (f ^ k) ≤ weighted_polynomial_height ℓ f ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact weighted_height_one_le ℓ
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (weighted_norm_mul_le_1 ℓ _ _).trans (mul_le_mul_of_nonneg_right ih (polynomial_bound_nonneg_1 _ _))

theorem weighted_height_prod_le (ℓ : ℝ) {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    weighted_polynomial_height ℓ (∏ i ∈ s, f i) ≤ ∏ i ∈ s, weighted_polynomial_height ℓ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty]; exact weighted_height_one_le ℓ
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (weighted_norm_mul_le_1 ℓ _ _).trans (mul_le_mul_of_nonneg_left ih (polynomial_bound_nonneg_1 _ _))

theorem weighted_height_substitution_le (ℓ : ℝ) {r' m : ℕ} (y : Fin r' → MvPolynomial (Fin r) F)
    (p : MvPolynomial (Fin r') F) {c K : ℝ} (exists_weighted_homogeneous_monic_relation : ∀ κ ∈ p.support, κ.degree < m)
    (hc : ∀ κ, house (p.coeff κ) ≤ c) (hy : ∀ i, weighted_polynomial_height ℓ (y i) ≤ K) (hK : 1 ≤ K) :
    weighted_polynomial_height ℓ (aeval y p) ≤ (m : ℝ) ^ r' * c * K ^ m := by
  classical
  have hc0 : 0 ≤ c := (house_nonneg _).trans (hc 0)
  have h_loc_5629 : ∀ κ ∈ p.support, weighted_polynomial_height ℓ (aeval y (monomial κ (p.coeff κ))) ≤ c * K ^ m := by
    intro κ hκ
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    refine (weighted_norm_mul_le_1 _ _ _).trans ?_
    refine mul_le_mul ((weighted_height_constant_le_house _ _).trans (hc κ)) ?_ (polynomial_bound_nonneg_1 _ _) hc0
    refine (weighted_height_prod_le _ _ _).trans ?_
    calc ∏ i ∈ κ.support, weighted_polynomial_height ℓ (y i ^ κ i) ≤ ∏ i ∈ κ.support, K ^ κ i :=
          prod_le_prod₀ (fun i _ => polynomial_bound_nonneg_1 _ _) fun i _ =>
            (polynomial_norm_pow_le_1 _ _ _).trans (pow_le_pow_left₀ (polynomial_bound_nonneg_1 _ _) (hy i) _)
      _ = K ^ κ.degree := by rw [prod_pow_eq_pow_sum, Finsupp.degree_apply]
      _ ≤ K ^ m := pow_le_pow_right₀ hK (exists_weighted_homogeneous_monic_relation κ hκ).le
  have hsum : aeval y p = ∑ κ ∈ p.support, aeval y (monomial κ (p.coeff κ)) := by
    conv_lhs => rw [as_sum p]
    rw [map_sum]
  rw [hsum]
  calc weighted_polynomial_height ℓ (∑ κ ∈ p.support, aeval y (monomial κ (p.coeff κ)))
      ≤ ∑ κ ∈ p.support, weighted_polynomial_height ℓ (aeval y (monomial κ (p.coeff κ))) := weighted_norm_sum_le_sum _ _ _
    _ ≤ ∑ κ ∈ p.support, c * K ^ m := sum_le_sum h_loc_5629
    _ = p.support.card * (c * K ^ m) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) ^ r' * (c * K ^ m) :=
        mul_le_mul_of_nonneg_right (card_le_pow_of_degree_lt _ exists_weighted_homogeneous_monic_relation) (by positivity)
    _ = _ := by ring

end CommonModulusApproximation_1

end w_arith.AllDegreesForm_1.NumberFieldPolynomial_8
