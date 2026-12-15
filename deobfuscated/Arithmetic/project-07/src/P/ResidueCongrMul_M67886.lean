module
public import P.IntermediateFieldBoundCondition_M41089

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Finset

namespace NumberFieldAbsoluteValue_4
variable {F : Type} [Field F]

lemma submodule_limit_model_mono_1 {K : Type} [NumberField F] [Field K] [Algebra F K] {t y f : K} {g g' : ℕ} {H H' : ℝ} (hf : SubmoduleLimitModel F t y g H f) (hg : g ≤ g') (hH : H ≤ H') :
    SubmoduleLimitModel F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_le_2249, h_loc_8034, h_ne_zero_85, he⟩ := hf
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_le_2249.trans hg,
    fun i j => (h_loc_8034 i j).trans hH, fun j => (h_ne_zero_85 j).trans hH, he⟩

lemma sized_mono {K : Type} [NumberField F] [Field K] [Algebra F K] {𝓑 : Med_100 F K} {P : F[X][X]} {y : K} {g : ℕ} {H H' : ℝ} (hS : Sized_1 𝓑 P y g H)
    (hH : H ≤ H') : Sized_1 𝓑 P y g H' where
  has_100 := hS.has_100
  model := hS.model
  degree := hS.degree
  height_le := hS.height_le.trans hH
  smooth := hS.smooth
  integral := hS.integral
  integral_inv := hS.integral_inv
  card_le := hS.card_le
  degree_le_card_standard_monomials := hS.degree_le_card_standard_monomials
  basis := fun l => ⟨submodule_limit_model_mono_1 (hS.basis l).1 le_rfl hH, submodule_limit_model_mono_1 (hS.basis l).2 le_rfl hH⟩
  table := fun l l' a j => (hS.table l l' a j).trans hH

lemma one_le_max_abs_mul_max_inv (w : AbsoluteValue F ℝ) (N : ℕ) : 1 ≤ max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) :=
  one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)

lemma residue_congr_mul {L : Type} [Field L] (z : FieldValuedPoint L F) {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  have hab : a * b ∈ z.A := z.A.mul_mem ha hb
  simp only [FieldValuedPoint.val, ha, hb, hab, ↓reduceDIte]
  rw [← map_mul]; rfl

lemma val_aeval_div {L : Type} [Field L] (z : FieldValuedPoint L F) (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) {a b : L}
    (ha : a ∈ z.A) (hb : b ∈ z.A) (analytic_polynomial_condition_of_special_linear : z.val b ≠ 0) : z.val (a / b) = z.val a / z.val b := by
  have pri_105 : b⁻¹ ∈ z.A := hinv b hb analytic_polynomial_condition_of_special_linear
  have hb1 : z.val b * z.val b⁻¹ = 1 := by
    have eva_108 : b ≠ 0 := by
      rintro rfl; apply analytic_polynomial_condition_of_special_linear; simp only [FieldValuedPoint.val, z.A.zero_mem, ↓reduceDIte]; exact map_zero z.φ
    rw [← residue_congr_mul z hb pri_105, mul_inv_cancel₀ eva_108]
    simp only [FieldValuedPoint.val, z.A.one_mem, ↓reduceDIte]
    exact map_one z.φ
  rw [div_eq_mul_inv, residue_congr_mul z ha pri_105, div_eq_mul_inv, eq_inv_of_mul_eq_one_right hb1]

lemma prod_zpow_sum_single {M A : Type} [Fintype M] [DecidableEq M] [Fintype A] (μ : M → ℝ)
    (j : A → M) (e : A → ℕ) (m : ℕ) (i₀ : M) :
    ∏ i, μ i ^ ((∑ b, e b • Pi.single (j b) (1 : ℤ) + m • Pi.single i₀ 1 : M → ℤ) i) =
      (∏ b, μ (j b) ^ e b) * μ i₀ ^ m := by
  have key : ∀ i, ((∑ b, e b • Pi.single (j b) (1 : ℤ) + m • Pi.single i₀ 1 : M → ℤ) i) =
      (((∑ b, if i = j b then e b else 0) + (if i = i₀ then m else 0) : ℕ) : ℤ) := by
    intro i; simp [Pi.single_apply, Finset.sum_apply]
  simp_rw [key, zpow_natCast, pow_add, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  simp [pow_ite]

lemma prod_single_eq_single_sum {M : Type} [Fintype M] [DecidableEq M] (μ : M → ℝ) (i : M) :
    ∏ x, μ x ^ ((Pi.single i 1 : M → ℤ) x) = μ i := by
  rw [Fintype.prod_eq_single i fun x hx => by simp [hx]]
  simp

lemma absolute_value_divisor_eq_one (w : AbsoluteValue F ℝ) (hna : IsNonarchimedean w) {d N : ℕ} (hd : d ∣ N)
    (hN : w (N : F) = 1) : w (d : F) = 1 := by
  obtain ⟨r, rfl⟩ := hd
  have h1 : w (d : F) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
  have h2 : w (r : F) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
  have h3 : w (d : F) * w (r : F) = 1 := by rw [← map_mul, ← Nat.cast_mul, hN]
  nlinarith [w.nonneg (d : F), w.nonneg (r : F)]

lemma rpow_le_rpow_of_one_le {ν a b : ℝ} (hν : 1 ≤ ν) (hab : a ≤ b) : ν ^ a ≤ ν ^ b :=
  Real.rpow_le_rpow_of_exponent_le hν hab

lemma abs_eval_le_of_coeff_le_one {A : Type} (w : AbsoluteValue F ℝ) (hna : IsNonarchimedean w)
    {transform_lift_condition_1 : MvPolynomial A F} {d : ℕ} (hH : transform_lift_condition_1.IsHomogeneous d) (hc : ∀ β, w (transform_lift_condition_1.coeff β) ≤ 1)
    {v : A → F} {μ : ℝ} (hμ : 0 ≤ μ) (wed_100 : ∀ a, w (v a) ≤ μ) : w (MvPolynomial.aeval v transform_lift_condition_1) ≤ μ ^ d := by
  have he : MvPolynomial.aeval v transform_lift_condition_1 = MvPolynomial.eval v transform_lift_condition_1 := rfl
  rw [he, MvPolynomial.eval_eq]
  rcases transform_lift_condition_1.support.eq_empty_or_nonempty with h0 | eva_108
  · rw [h0, Finset.sum_empty, map_zero]; positivity
  refine (hna.apply_sum_le_sup eva_108).trans (Finset.sup'_le _ _ fun β hβ => ?_)
  have exists_weighted_homogeneous_monic_relation : ∑ i ∈ β.support, β i = d := by
    have := hH (MvPolynomial.mem_support_iff.1 hβ)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [map_mul, map_prod]
  calc w (transform_lift_condition_1.coeff β) * ∏ i ∈ β.support, w (v i ^ β i)
      ≤ 1 * ∏ i ∈ β.support, μ ^ β i := by
        refine mul_le_mul (hc β) ?_ (Finset.prod_nonneg fun i _ => w.nonneg _) zero_le_one
        gcongr with i hi
        rw [map_pow]; exact pow_le_pow_left₀ (w.nonneg _) (wed_100 i) _
    _ = μ ^ d := by rw [one_mul, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]

lemma support_card_linear_substitution {R A J : Type} [CommRing R] [Fintype J] [DecidableEq J] (u : J → A → R)
    (H : MvPolynomial A R) {d : ℕ} (hH : H.IsHomogeneous d) :
    (map_of_equiv_add_smul u H).support.card ≤ (d + 1) ^ Fintype.card J := by
  classical
  have hh : (map_of_equiv_add_smul u H).IsHomogeneous (1 * d) :=
    hH.aeval _ fun a =>
      MvPolynomial.IsHomogeneous.sum _ _ _ fun x _ => MvPolynomial.isHomogeneous_C_mul_X _ _
  rw [one_mul] at hh
  have hle : ∀ β ∈ (map_of_equiv_add_smul u H).support, ∀ j, β j ≤ d := by
    intro β hβ j
    have exists_weighted_homogeneous_monic_relation : ∑ i ∈ β.support, β i = d := by
      have := hh (MvPolynomial.mem_support_iff.1 hβ)
      simpa [Finsupp.weight_apply, Finsupp.sum] using this
    by_cases hj : j ∈ β.support
    · rw [← exists_weighted_homogeneous_monic_relation]; exact Finset.single_le_sum (fun i _ => Nat.zero_le _) hj
    · rw [Finsupp.notMem_support_iff.1 hj]; exact Nat.zero_le _
  let f : (J →₀ ℕ) → J → Fin (d + 1) := fun β j => ⟨min (β j) d, by omega⟩
  have hinj : Set.InjOn f (map_of_equiv_add_smul u H).support := by
    intro β hβ β' hβ' he
    ext j
    have := congr_arg (fun g => (g j : ℕ)) he
    simp only [f] at this
    rwa [min_eq_left (hle β hβ j), min_eq_left (hle β' hβ' j)] at this
  calc (map_of_equiv_add_smul u H).support.card ≤ (Finset.univ : Finset (J → Fin (d + 1))).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    _ = (d + 1) ^ Fintype.card J := by simp
namespace AbsoluteValueBounds_1
variable {F J : Type} [Field F] [Fintype J] (w : AbsoluteValue F ℝ) (ψ : J → ℝ)

def mv_polynomial_height_condition_3 (p : MvPolynomial J F) : Prop := ∀ β : J →₀ ℕ, w (p.coeff β) ≤ ∏ j, ψ j ^ β j

variable {w ψ}

lemma normalized_inverse_zero (hψ : ∀ j, 0 ≤ ψ j) : mv_polynomial_height_condition_3 w ψ 0 := fun β => by
  have h0 : (0 : MvPolynomial J F).coeff β = 0 := by simp
  rw [h0, map_zero]; exact Finset.prod_nonneg fun j _ => pow_nonneg (hψ j) _

lemma normalized_inverse_data_constant (hψ : ∀ j, 0 ≤ ψ j) {c : F} (hc : w c ≤ 1) : mv_polynomial_height_condition_3 w ψ (MvPolynomial.C c) := fun β => by
  classical
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · subst h; simpa using hc
  · rw [map_zero]; exact Finset.prod_nonneg fun j _ => pow_nonneg (hψ j) _

lemma normalized_inverse_add (hna : IsNonarchimedean w) {p q : MvPolynomial J F} (hp : mv_polynomial_height_condition_3 w ψ p) (hq : mv_polynomial_height_condition_3 w ψ q) :
    mv_polynomial_height_condition_3 w ψ (p + q) := fun β => by
  have hs : (p + q).coeff β = p.coeff β + q.coeff β := by simp
  rw [hs]
  exact (hna _ _).trans (max_le (hp β) (hq β))

lemma normalized_inverse_data_mul_2 (hna : IsNonarchimedean w) (hψ : ∀ j, 0 ≤ ψ j) {p q : MvPolynomial J F} (hp : mv_polynomial_height_condition_3 w ψ p)
    (hq : mv_polynomial_height_condition_3 w ψ q) : mv_polynomial_height_condition_3 w ψ (p * q) := fun β => by
  classical
  rw [MvPolynomial.coeff_mul]
  have eva_108 : (Finset.HasAntidiagonal.antidiagonal β).Nonempty := ⟨(0, β), by simp⟩
  refine (hna.apply_sum_le_sup eva_108).trans (Finset.sup'_le _ _ fun x hx => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [map_mul]
  calc w (p.coeff x.1) * w (q.coeff x.2) ≤ (∏ j, ψ j ^ x.1 j) * ∏ j, ψ j ^ x.2 j :=
        mul_le_mul (hp _) (hq _) (w.nonneg _) (Finset.prod_nonneg fun j _ => pow_nonneg (hψ j) _)
    _ = ∏ j, ψ j ^ β j := by
        rw [← Finset.prod_mul_distrib, ← hx]
        exact Finset.prod_congr rfl fun j _ => by rw [Finsupp.add_apply, pow_add]

lemma norm_bound_le_triple_sum (hna : IsNonarchimedean w) (hψ : ∀ j, 0 ≤ ψ j) {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial J F) (hf : ∀ i ∈ s, mv_polynomial_height_condition_3 w ψ (f i)) : mv_polynomial_height_condition_3 w ψ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact normalized_inverse_zero hψ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact normalized_inverse_add hna (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma valuation_pow_mul_le (hna : IsNonarchimedean w) (hψ : ∀ j, 0 ≤ ψ j) {p : MvPolynomial J F} (hp : mv_polynomial_height_condition_3 w ψ p)
    (n : ℕ) : mv_polynomial_height_condition_3 w ψ (p ^ n) := by
  induction n with
  | zero => rw [pow_zero, ← MvPolynomial.C_1]; exact normalized_inverse_data_constant hψ (by simp)
  | succ n ih => rw [pow_succ]; exact normalized_inverse_data_mul_2 hna hψ ih hp

lemma weighted_condition_prod (hna : IsNonarchimedean w) (hψ : ∀ j, 0 ≤ ψ j) {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial J F) (hf : ∀ i ∈ s, mv_polynomial_height_condition_3 w ψ (f i)) : mv_polynomial_height_condition_3 w ψ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, ← MvPolynomial.C_1]; exact normalized_inverse_data_constant hψ (by simp)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact normalized_inverse_data_mul_2 hna hψ (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma weighted_bound_const_mul_var [DecidableEq J] (hψ : ∀ j, 0 ≤ ψ j) {c : F} (j : J) (hc : w c ≤ ψ j) :
    mv_polynomial_height_condition_3 w ψ (MvPolynomial.C c * MvPolynomial.X j) := fun β => by
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  split_ifs with h
  · subst h
    rw [mul_one, Fintype.prod_eq_single j fun i hi => by simp [Ne.symm hi]]
    simpa using hc
  · rw [mul_zero, map_zero]; exact Finset.prod_nonneg fun j _ => pow_nonneg (hψ j) _

end AbsoluteValueBounds_1

open AbsoluteValueBounds_1 in
lemma nonarchimedean_substitution_bound {F A J : Type} [Field F] [Fintype J] (w : AbsoluteValue F ℝ) (hna : IsNonarchimedean w)
    (H : MvPolynomial A F) (hc : ∀ β, w (H.coeff β) ≤ 1) (u : J → A → F) (ψ : J → ℝ) (hψ : ∀ j, 0 ≤ ψ j)
    (hu : ∀ j a, w (u j a) ≤ ψ j) : ∀ β : J →₀ ℕ, w ((map_of_equiv_add_smul u H).coeff β) ≤ ∏ j, ψ j ^ β j := by
  classical
  have hf : ∀ a, mv_polynomial_height_condition_3 w ψ (∑ j, MvPolynomial.C (u j a) * MvPolynomial.X j) := fun a =>
    norm_bound_le_triple_sum hna hψ _ _ fun j _ => weighted_bound_const_mul_var hψ j (hu j a)
  have key : mv_polynomial_height_condition_3 w ψ (map_of_equiv_add_smul u H) := by
    unfold map_of_equiv_add_smul
    rw [MvPolynomial.as_sum H, map_sum]
    refine norm_bound_le_triple_sum hna hψ _ _ fun β _ => ?_
    rw [MvPolynomial.aeval_monomial]
    refine normalized_inverse_data_mul_2 hna hψ ?_ (weighted_condition_prod hna hψ _ _ fun a _ => valuation_pow_mul_le hna hψ (hf a) _)
    rw [MvPolynomial.algebraMap_eq]
    exact normalized_inverse_data_constant hψ (hc β)
  exact key


lemma projective_functional_homogeneous {L A : Type} [Field L] (z : FieldValuedPoint L F) {H : MvPolynomial A L} {d : ℕ}
    (hH : H.IsHomogeneous d) : (projective_functional z H).IsHomogeneous d := by
  classical
  unfold projective_functional
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun β hβ => ?_
  refine MvPolynomial.isHomogeneous_monomial _ ?_
  rw [Finsupp.degree_eq_weight_one]
  exact hH (MvPolynomial.mem_support_iff.1 hβ)

lemma sum_smul_single_eq {M : Type} [DecidableEq M] (β : M →₀ ℕ) :
    (β.sum fun i k => k • (Pi.single i (1 : ℤ) : M → ℤ)) = fun i => (β i : ℤ) := by
  funext i
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero,
    Finset.sum_ite_eq]
  split_ifs with h
  · simp
  · simp [Finsupp.notMem_support_iff.1 h]

lemma monotone_valuation_bound (hPG : weighted_filtration_of_absolute_value) (h_arg_13717 : nonarchimedean_bound) (uniform_number_field_tuple_estimate : ded_100)
    (hPow : archimedean_bound_3) (h_le_6322 : weighted_filtration_polynomial_system_condition) (analytic_polynomial_condition_13 : weighted_polynomial_filtration_extension) (h_mem_1944 : valuation_normalization_3) (G : ℕ → ℕ)
    (hG : Monotone G) {K : Type} [NumberField F] [Field K] [Algebra F K] (𝓑 : Med_100 F K)
    (q : 𝓑.sta_100 → poi_100 F K) (ModularBranchData : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ Empty)) (matrix_transform_complexity : FieldValuedPoint ModularBranchData.L F) (Γ : Finset K)
    (g k' D₀ D₁ : ℕ)
    (hΓ : ∀ (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] (x : M → poi_100 F K) (k D L : ℕ)
        (S : WeightedRingFiltration F M L), Fintype.card M ≤ g → (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → G (g + k) ≤ D →
          4 * D ≤ L → PeriodDerivativeBounds 𝓑 q x Γ S → ∀ e ≤ Fintype.card 𝓑.sta_100, ∀ β : M →₀ ℕ,
            (map_of_equiv_add_smul (fun i a => value_1 (x i) (𝓑.s a)) (projective_functional matrix_transform_complexity (standard_monomial_polynomial_1 ModularBranchData e D))).coeff β ∈
              S.V (fun i => β i) (D ^ 2 / (k + 1)) (G (g + D)))
    (h_loc_8654 : G (g + k') ≤ D₀) (h_loc_16277 : 1 ≤ D₀)
    (M' : Type) [Fintype M'] [DecidableEq M'] [Nonempty M'] (x' : M' → poi_100 F K)
    (hM' : Fintype.card M' ≤ g) (hst : ∀ i, ∀ f ∈ (x' i).1, 𝓑.D f ∈ (x' i).1) (w : AbsoluteValue F ℝ)
    (μ : M' → ℝ) (ν θ : ℝ) (hμ : ∀ i, 0 < μ i) (hν : 1 ≤ ν) (hθ : 1 ≤ θ)
    (h_loc_6551 : IsNonarchimedean w ∨ 2 ≤ θ) (h_loc_16978 : ∀ j : ℕ, j ≤ 4 * D₁ → w (j : F)⁻¹ ≤ θ)
    (h_loc_6016 : ∀ i, ∀ f ∈ Γ, f ∈ (x' i).1 ∧ w (value_1 (x' i) f) ≤ ν ∧ ∀ m < 4 * D₁, 𝓑.D^[m] f ≠ 0 →
      value_1 (x' i) (𝓑.D^[m] f) ≠ 0 ∧
        w (value_1 (x' i) (𝓑.D^[m + 1] f) / value_1 (x' i) (𝓑.D^[m] f)) ≤ μ i)
    (hdiff : ∀ i (c : F), (∃ l ≠ i, c = value_1 (x' l) 𝓑.t) ∨ (∃ j, c = value_1 (q j) 𝓑.t) ∨
      (∃ e ≤ Fintype.card 𝓑.sta_100, c = (e : ℕ)) → value_1 (x' i) 𝓑.t ≠ c ∧ w (value_1 (x' i) 𝓑.t - c)⁻¹ ≤ μ i) :
    ∃ S : WeightedRingFiltration F M' (4 * D₁), (∀ α ρ l a, a ∈ S.V α ρ l ↔ w a ≤ θ ^ l * (∏ i, μ i ^ α i) * ν ^ ρ) ∧
      ∀ H ∈ standard_monomial_family ModularBranchData matrix_transform_complexity D₀ D₁, ∀ β : M' →₀ ℕ,
        (map_of_equiv_add_smul (fun i a => value_1 (x' i) (𝓑.s a)) H).coeff β ∈ S.V (β.sum fun i k => k • Pi.single i 1)
          ((D₁.factorial ^ 2 : ℕ) / (k' + 1)) (D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g)) := by
  classical
  obtain ⟨S, hS⟩ := hPG F M' (4 * D₁) w μ ν θ hμ hν hθ h_loc_6551 h_loc_16978
  have hT : PeriodDerivativeBounds 𝓑 q x' Γ S :=
    h_arg_13717 uniform_number_field_tuple_estimate F K 𝓑 q M' x' Γ (4 * D₁) S w μ ν θ hμ hν hθ hS hst h_loc_6016 hdiff
  refine ⟨S, hS, fun H hH β => ?_⟩
  obtain ⟨⟨e, D⟩, hp, rfl⟩ := Finset.mem_image.1 hH
  obtain ⟨he, hD⟩ := Finset.mem_product.1 hp
  have lie_bracket_eq_zero_of_ne : e ≤ Fintype.card 𝓑.sta_100 := Nat.lt_succ_iff.1 (Finset.mem_range.1 he)
  obtain ⟨hD0, hD1⟩ := Finset.mem_Icc.1 hD
  have hlt_101 : 1 ≤ D := h_loc_16277.trans hD0
  have h_loc_18302 : (projective_functional matrix_transform_complexity (standard_monomial_polynomial_1 ModularBranchData e D)).IsHomogeneous (D ^ 2) :=
    projective_functional_homogeneous matrix_transform_complexity ((h_mem_1944 F K 𝓑 Empty ModularBranchData).2 e D).1
  have hc := hΓ M' x' k' D (4 * D₁) S hM' hst (h_loc_8654.trans hD0) (by omega) hT e lie_bracket_eq_zero_of_ne
  have hsupp : (map_of_equiv_add_smul (fun i a => value_1 (x' i) (𝓑.s a)) (projective_functional matrix_transform_complexity (standard_monomial_polynomial_1 ModularBranchData e D))).support.card ≤
      2 ^ ((D ^ 2 + 1) * Fintype.card M') := by
    calc _ ≤ (D ^ 2 + 1) ^ Fintype.card M' := support_card_linear_substitution _ _ h_loc_18302
      _ ≤ (2 ^ (D ^ 2 + 1)) ^ Fintype.card M' := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      _ = _ := by rw [← pow_mul]
  have hmem := hPow h_le_6322 analytic_polynomial_condition_13 F M' M' 𝓑.sta_100 (4 * D₁) S (fun i => Pi.single i 1)
    (fun i a => value_1 (x' i) (𝓑.s a)) (projective_functional matrix_transform_complexity (standard_monomial_polynomial_1 ModularBranchData e D)) ((D : ℝ) ^ 2 / (k' + 1)) (G (g + D))
    ((D ^ 2 + 1) * Fintype.card M') (D₁.factorial ^ 2 / D ^ 2) hsupp
    (fun β => by simpa only [sum_smul_single_eq] using hc β) β
  have hdvd : D ^ 2 ∣ D₁.factorial ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_factorial hlt_101 hD1) 2
  refine S.mono _ _ _ _ _ (le_of_eq ?_) ?_ hmem
  · have e1 : ((D₁.factorial ^ 2 / D ^ 2 : ℕ) : ℝ) * (D : ℝ) ^ 2 = ((D₁.factorial ^ 2 : ℕ) : ℝ) := by
      rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
    rw [← e1]; ring
  · refine Nat.mul_le_mul (Nat.div_le_self _ _) (add_le_add (hG (by omega)) (Nat.mul_le_mul ?_ hM'))
    exact Nat.add_le_add_right (Nat.pow_le_pow_left hD1 2) 1

lemma sum_smul_single_inl {M B : Type} [DecidableEq M] (β : M ⊕ B →₀ ℕ) (i : M) :
    (β.sum fun j k => k • (Sum.elim (fun i => (Pi.single i (1 : ℤ) : M → ℤ)) (fun _ => 0) j)) i =
      (β (Sum.inl i) : ℤ) := by
  classical
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single (Sum.inl i)]
  · simp
  · rintro (i' | b) _ eva_108
    · have : i ≠ i' := fun h => eva_108 (by rw [h])
      simp [Pi.single_apply, this]
    · simp
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

lemma absolute_value_bound_of_monotone (hPG : weighted_filtration_of_absolute_value) (h_mem_504 : global_place_estimate) (h_arg_13717 : nonarchimedean_bound)
    (uniform_number_field_tuple_estimate : ded_100) (hPow : archimedean_bound_3) (h_le_6322 : weighted_filtration_polynomial_system_condition) (analytic_polynomial_condition_13 : weighted_polynomial_filtration_extension) (h_mem_1944 : valuation_normalization_3)
    (h_loc_6143 : place_condition_over_number_fields) (G : ℕ → ℕ) (hG : Monotone G) (h_arg_9786 : growth_window_condition G)
    {K : Type} [NumberField F] [Field K] [Algebra F K] (𝓑 : Med_100 F K) (y : K) (H : ℝ)
    (q : 𝓑.sta_100 → poi_100 F K) (ModularBranchData : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ Empty)) (matrix_transform_complexity : FieldValuedPoint ModularBranchData.L F) (Γ : Finset K)
    (g k k' D₀ D₁ g'' height_one_prime_weight : ℕ)
    (hΓ : ∀ (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] (x : M → poi_100 F K) (k D L : ℕ)
        (S : WeightedRingFiltration F M L), Fintype.card M ≤ g → (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → G (g + k) ≤ D →
          4 * D ≤ L → PeriodDerivativeBounds 𝓑 q x Γ S → ∀ e ≤ Fintype.card 𝓑.sta_100, ∀ β : M →₀ ℕ,
            (map_of_equiv_add_smul (fun i a => value_1 (x i) (𝓑.s a)) (projective_functional matrix_transform_complexity (standard_monomial_polynomial_1 ModularBranchData e D))).coeff β ∈
              S.V (fun i => β i) (D ^ 2 / (k + 1)) (G (g + D)))
    (h_loc_8654 : G (g + k') ≤ D₀) (h_loc_16277 : 1 ≤ D₀) (hk' : (k' : ℝ) + 1 = 2 ^ Fintype.card 𝓑.sta_100 * ((k : ℝ) + 1))
    (h_loc_9780 : TranslationInvariantForms ⊥ (D₁.factorial ^ 2) (standard_monomial_family ModularBranchData matrix_transform_complexity D₀ D₁))
    (hg1 : D₁.factorial ^ 2 + (standard_monomial_family ModularBranchData matrix_transform_complexity D₀ D₁).card + Fintype.card 𝓑.sta_100 ≤ g'')
    (hg2 : D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g) ≤ g'') (h_ne_zero_180 : G g'' ≤ height_one_prime_weight)
    (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M)) (j : 𝓑.sta_100 ↪ M)
    (hM : Fintype.card M ≤ g) (hMg : Fintype.card M + Fintype.card 𝓑.sta_100 ≤ g'')
    (x : M → poi_100 F K) (z : FieldValuedPoint P.L F) (hx : ∀ i, Int_103 𝓑 y H (x i)) (hz : CompatiblePointEvaluation P z (Sum.elim q x))
    (hsx : ∀ i a, 𝓑.s a ∈ (x i).1) (dif_105 : (Matrix.of fun b c => value_1 (x (j c)) (𝓑.s b)).det ≠ 0) :
    ∃ (c : 𝓑.sta_100 → F) (m : 𝓑.sta_100 → ℕ) (e : 𝓑.sta_100 → 𝓑.sta_100 → ℕ),
      (∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.sta_100 * m a) ∧
      ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ), (IsNonarchimedean w ∨ ∀ n : ℕ, (n : ℝ) ≤ w n) → (∀ i, 0 < μ i) →
        (∀ ν : ℝ, 1 ≤ ν →
          (∀ i, ∀ f ∈ Γ, f ∈ (x i).1 ∧ w (value_1 (x i) f) ≤ ν ∧ ∀ m < 4 * D₁, 𝓑.D^[m] f ≠ 0 →
            value_1 (x i) (𝓑.D^[m] f) ≠ 0 ∧
              w (value_1 (x i) (𝓑.D^[m + 1] f) / value_1 (x i) (𝓑.D^[m] f)) ≤ μ i) →
          (∀ i (c : F), (∃ l ≠ i, c = value_1 (x l) 𝓑.t) ∨ (∃ j, c = value_1 (q j) 𝓑.t) ∨
            (∃ e ≤ Fintype.card 𝓑.sta_100, c = (e : ℕ)) →
              value_1 (x i) 𝓑.t ≠ c ∧ w (value_1 (x i) 𝓑.t - c)⁻¹ ≤ μ i) →
          ∀ a i, w (c a * z.val (dual_number_eval_1 P j a i) ^ m a) ≤
            max 1 (w ((2 ^ height_one_prime_weight * (4 * D₁).factorial ^ height_one_prime_weight : ℕ) : F)) *
              max 1 (w ((2 ^ height_one_prime_weight * (4 * D₁).factorial ^ height_one_prime_weight : ℕ) : F)⁻¹) *
              ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1)))) ∧
        (IsNonarchimedean w →
          (∀ e' ≤ Fintype.card 𝓑.sta_100, ∀ D β, D ≤ D₁ → w ((projective_functional matrix_transform_complexity (standard_monomial_polynomial_1 ModularBranchData e' D)).coeff β) ≤ 1) →
          (∀ i a, w (z.val (exi_110 P (.inr i) a)) ≤ μ i) →
          ∀ a b, w (c a * z.val (complex_matrix_coefficient P j a b) ^ m a) ≤ ∏ b', μ (j b') ^ e a b') := by
  classical
  obtain ⟨v, wed_100, hvc, h_loc_23247⟩ := h_loc_6143 uniform_number_field_tuple_estimate F K 𝓑 y H q M P j x z hx hz dif_105
  have hn : 0 < D₁.factorial ^ 2 := by positivity
  choose c m e hc hm he hE using fun a =>
    h_arg_9786 F 𝓑.sta_100 (D₁.factorial ^ 2) g'' (standard_monomial_family ModularBranchData matrix_transform_complexity D₀ D₁) v a hn h_loc_9780 hg1
  refine ⟨c, m, e, fun a => ⟨hc a, hm a, he a⟩, fun w μ hw hμ => ⟨fun ν hν h_loc_6016 hdiff a i => ?_,
    fun hna hint weierstrass_root_parameters a b => ?_⟩⟩
  · obtain ⟨θ, h_le_5931, h_loc_6551, h_loc_16978, h_loc_14414⟩ := h_mem_504 F w (4 * D₁) height_one_prime_weight hw
    obtain ⟨S, hS, hSc⟩ := monotone_valuation_bound hPG h_arg_13717 uniform_number_field_tuple_estimate hPow h_le_6322 analytic_polynomial_condition_13 h_mem_1944 G hG 𝓑 q ModularBranchData matrix_transform_complexity Γ g k' D₀ D₁ hΓ
      h_loc_8654 h_loc_16277 M x hM (fun i => (hx i).1) w μ ν θ hμ hν h_le_5931 h_loc_6551 h_loc_16978 h_loc_6016 hdiff
    have h_loc_3226 : ((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1) =
        1 / ((k' : ℝ) + 1) * ((D₁.factorial ^ 2 : ℕ) : ℝ) := by ring
    have h := hE a M M (4 * D₁) S (fun i => Pi.single i 1) (fun i a => value_1 (x i) (𝓑.s a)) j
      (1 / ((k' : ℝ) + 1)) (by positivity) (by omega) (fun b => (wed_100 b).symm)
      (fun transform_lift_condition_1 h_loc_6203 β => S.mono _ _ _ _ _ (le_of_eq h_loc_3226) hg2 (hSc transform_lift_condition_1 h_loc_6203 β)) i
    rw [hS, prod_zpow_sum_single] at h
    have hν' : (2 : ℝ) ^ Fintype.card 𝓑.sta_100 * (1 / ((k' : ℝ) + 1)) * (m a : ℝ) =
        (m a : ℝ) / (k + 1) := by
      rw [hk']; field_simp
    rw [hν'] at h
    rw [(h_loc_23247 a i).2]
    have h_loc_10794 : θ ^ G g'' ≤ max 1 (w ((2 ^ height_one_prime_weight * (4 * D₁).factorial ^ height_one_prime_weight : ℕ) : F)) *
        max 1 (w ((2 ^ height_one_prime_weight * (4 * D₁).factorial ^ height_one_prime_weight : ℕ) : F)⁻¹) :=
      (pow_le_pow_right₀ h_le_5931 h_ne_zero_180).trans h_loc_14414
    have hX : 0 ≤ (∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1)) := by
      exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun b _ => pow_nonneg (hμ _).le _)
        (pow_nonneg (hμ i).le _)) (Real.rpow_nonneg (by linarith) _)
    refine h.trans ?_
    rw [mul_assoc (θ ^ G g'')]
    exact mul_le_mul_of_nonneg_right h_loc_10794 hX
  · obtain ⟨S₀, h_loc_5334⟩ := hPG F M 0 w μ 1 1 hμ le_rfl le_rfl (Or.inl hna) (fun j hj => by
      rw [Nat.le_zero.1 hj]; simp)
    let wt : M ⊕ 𝓑.sta_100 → M → ℤ := Sum.elim (fun i => Pi.single i 1) (fun _ => 0)
    let u : M ⊕ 𝓑.sta_100 → 𝓑.sta_100 → F := Sum.elim (fun i a => value_1 (x i) (𝓑.s a)) (fun b => Pi.single b 1)
    have h_le_179 : ∀ i a, w (value_1 (x i) (𝓑.s a)) ≤ μ i := fun i a => by
      have h2 : z.val (exi_110 P (.inr i) a) = value_1 (x i) (𝓑.s a) := (hz.mem (.inr i) _ (hsx i a)).2
      rw [← h2]; exact weierstrass_root_parameters i a
    have h_le_2911 : ∀ transform_lift_condition_1 ∈ standard_monomial_family ModularBranchData matrix_transform_complexity D₀ D₁, ∀ β, w (transform_lift_condition_1.coeff β) ≤ 1 := by
      intro transform_lift_condition_1 h_loc_6203 β
      obtain ⟨⟨e', D⟩, hp, rfl⟩ := Finset.mem_image.1 h_loc_6203
      obtain ⟨lie_bracket_eq_zero_of_ne, hD⟩ := Finset.mem_product.1 hp
      have hb : AbsoluteValueBounds_1.mv_polynomial_height_condition_3 w (fun _ : 𝓑.sta_100 => (1 : ℝ)) (projective_functional matrix_transform_complexity (standard_monomial_polynomial_1 ModularBranchData e' D)) := fun β => by
        simpa using hint e' (Nat.lt_succ_iff.1 (Finset.mem_range.1 lie_bracket_eq_zero_of_ne)) D β (Finset.mem_Icc.1 hD).2
      simpa using AbsoluteValueBounds_1.valuation_pow_mul_le hna (fun _ => zero_le_one) hb _ β
    have hψ : ∀ j : M ⊕ 𝓑.sta_100, 0 ≤ Sum.elim μ (fun _ => (1 : ℝ)) j := by
      rintro (i | b)
      · exact (hμ i).le
      · exact zero_le_one
    have hu : ∀ j a, w (u j a) ≤ Sum.elim μ (fun _ => (1 : ℝ)) j := by
      rintro (i | b) a'
      · exact h_le_179 i a'
      · simp only [u, Sum.elim_inr, Pi.single_apply]
        split_ifs <;> simp
    have h := hE a M (M ⊕ 𝓑.sta_100) 0 S₀ wt u (Sum.inl ∘ j) 0 le_rfl
      (by rw [Fintype.card_sum]; exact hMg) (fun b => by simp [u, wed_100 b])
      (fun transform_lift_condition_1 h_loc_6203 β => by
        rw [h_loc_5334]
        have hb := nonarchimedean_substitution_bound w hna transform_lift_condition_1 (h_le_2911 transform_lift_condition_1 h_loc_6203) u _ hψ hu β
        rw [Fintype.prod_sum_type] at hb
        simp only [Sum.elim_inl, Sum.elim_inr, one_pow, Finset.prod_const_one, mul_one] at hb
        simp only [one_pow, one_mul, Real.one_rpow, mul_one]
        refine hb.trans (le_of_eq (Finset.prod_congr rfl fun i _ => ?_))
        rw [sum_smul_single_inl, zpow_natCast])
      (Sum.inr b)
    rw [h_loc_5334] at h
    have hw : (∑ b', e a b' • wt ((Sum.inl ∘ j) b') + m a • wt (Sum.inr b)) =
        ∑ b', e a b' • Pi.single (j b') (1 : ℤ) + 0 • Pi.single (j b) (1 : ℤ) := by
      simp [wt]
    have valuation_polynomial_data : u (Sum.inr b) = Pi.single b 1 := rfl
    rw [hw, prod_zpow_sum_single, valuation_polynomial_data] at h
    rw [(hvc a b).2]
    simpa using h

end NumberFieldAbsoluteValue_4
end Corollaries_1.Curves_1
