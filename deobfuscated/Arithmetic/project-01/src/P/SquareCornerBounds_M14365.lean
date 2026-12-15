import P.ExistsGluedResidueData_M36312

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField MvPolynomial

private def SquareCornerBounds {R : Type} [CommRing R] (m : Ideal R) (d : ℕ) (x y : R) : Prop :=
  y ∈ m ^ d ∧ x - y ∈ m ^ (d + 1)

private theorem SquareCornerBounds.mul {R : Type} [CommRing R] {m : Ideal R} {d e : ℕ} {x y x' y' : R}
    (h : SquareCornerBounds m d x y) (h' : SquareCornerBounds m e x' y') : SquareCornerBounds m (d + e) (x * x') (y * y') := by
  refine ⟨by rw [pow_add]; exact Ideal.mul_mem_mul h.1 h'.1, ?_⟩
  have hx : x ∈ m ^ d := by
    have := Ideal.add_mem _ h.1 (Ideal.pow_le_pow_right (Nat.le_succ d) h.2)
    rwa [add_sub_cancel] at this
  have e1 : x * x' - y * y' = x * (x' - y') + (x - y) * y' := by ring
  rw [e1]
  refine Ideal.add_mem _ ?_ ?_
  · have := Ideal.mul_mem_mul hx h'.2
    rwa [← pow_add, show d + (e + 1) = d + e + 1 by omega] at this
  · have := Ideal.mul_mem_mul h.2 h'.1
    rwa [← pow_add, show d + 1 + e = d + e + 1 by omega] at this

private theorem SquareCornerBounds.tendsto_of_flat_valuation_transfer {R : Type} [CommRing R] (m : Ideal R) : SquareCornerBounds m 0 (1 : R) 1 :=
  ⟨by simp, by simp⟩

private theorem SquareCornerBounds.pow {R : Type} [CommRing R] {m : Ideal R} {d : ℕ} {x y : R}
    (h : SquareCornerBounds m d x y) (k : ℕ) : SquareCornerBounds m (d * k) (x ^ k) (y ^ k) := by
  induction k with
  | zero => simpa using SquareCornerBounds.tendsto_of_flat_valuation_transfer m
  | succ k ih => rw [Nat.mul_succ, pow_succ, pow_succ]; exact ih.mul h

private theorem SquareCornerBounds.witt_filtration_finset_prod {R ι : Type} [CommRing R] {m : Ideal R} (u : Finset ι) (d : ι → ℕ)
    (x y : ι → R) (h : ∀ i ∈ u, SquareCornerBounds m (d i) (x i) (y i)) :
    SquareCornerBounds m (∑ i ∈ u, d i) (∏ i ∈ u, x i) (∏ i ∈ u, y i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using SquareCornerBounds.tendsto_of_flat_valuation_transfer m
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a u)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem eq_zero_or_single_of_degree_lt_two {r : ℕ} (x : Fin r →₀ ℕ) (hx : x.degree < 2) :
    x = 0 ∨ ∃ k, x = Finsupp.single k 1 := by
  by_cases h0 : x = 0
  · exact Or.inl h0
  right
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 h0
  refine ⟨k, ?_⟩
  have hkx : x k ≤ x.degree := Finsupp.le_degree k x
  have val_151 : x k = 1 := by simp at hk; omega
  ext j
  by_cases hj : j = k
  · subst hj; simp [val_151]
  · rw [Finsupp.single_apply, ite_eq_right_iff.2 (fun h => absurd h.symm hj)]
    by_contra eva_108
    have : x j + x k ≤ x.degree := by
      rw [Finsupp.degree_eq_sum]
      have := Finset.add_le_sum (f := fun i => x i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j) (Finset.mem_univ k) hj
      exact this
    omega

private theorem coeff_linear_mul {r : ℕ} {R : Type} [CommRing R] (k : Fin r)
    (p q : MvPolynomial (Fin r) R) :
    (p * q).coeff (Finsupp.single k 1) =
      p.coeff 0 * q.coeff (Finsupp.single k 1) + p.coeff (Finsupp.single k 1) * q.coeff 0 := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ]

private theorem map_aeval_int {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (k : A →+* B) (v : ι → A)
    (P : MvPolynomial ι ℤ) : k (aeval v P) = aeval (k ∘ v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

section Expansion
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F)

private def cast_integer_polynomial : MvPolynomial (Fin r) ℤ →+* MvPolynomial (Fin r) F :=
  (aeval fun i => C ((s i : 𝓞 F) : F) + X i : MvPolynomial (Fin r) ℤ →ₐ[ℤ] _).toRingHom

private def polynomial_eval_hom : MvPolynomial (Fin r) ℤ →+* F :=
  (aeval fun i => ((s i : 𝓞 F) : F) : MvPolynomial (Fin r) ℤ →ₐ[ℤ] F).toRingHom

private def cast_integer_polynomial_1 (g : MvPolynomial (Fin r) ℤ) : MvPolynomial (Fin r) F :=
  ∑ k, C ((cast_integer_polynomial s g).coeff (Finsupp.single k 1)) * X k

omit [NumberField F] in
private theorem cast_integer_polynomial_eq_map_taylor (P : MvPolynomial (Fin r) ℤ) :
    cast_integer_polynomial s P = map (algebraMap (𝓞 F) F) (taylor_hom_subst s P) := by
  rw [taylor_hom_subst, map_aeval_int (map (algebraMap (𝓞 F) F)) (fun i => C (s i) + X i) P]
  simp [cast_integer_polynomial, Function.comp_def]

omit [NumberField F] in
private theorem cast_polynomial_coeff_zero (P : MvPolynomial (Fin r) ℤ) :
    (cast_integer_polynomial s P).coeff 0 = polynomial_eval_hom s P := by
  rw [← constantCoeff_eq]
  simp only [cast_integer_polynomial, polynomial_eval_hom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [show (constantCoeff : MvPolynomial (Fin r) F →+* F)
      (aeval (fun i => C ((s i : 𝓞 F) : F) + X i) P)
    = _ from map_aeval_int _ _ P]
  simp [Function.comp_def]

private theorem mem_witt_constraints_iff (P : MvPolynomial (Fin r) ℤ) :
    P ∈ witt_constraint_polynomials s ↔ polynomial_eval_hom s P = 0 := by
  rw [witt_constraint_polynomials, RingHom.mem_ker]
  simp only [polynomial_eval_hom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [show (aeval fun i => ((s i : 𝓞 F) : F)) P = algebraMap (𝓞 F) F (aeval s P) from
    (map_aeval_int (algebraMap (𝓞 F) F) s P).symm]
  exact ⟨fun h => by rw [h, map_zero], fun h => IsFractionRing.injective (𝓞 F) F (by simpa using h)⟩

omit [NumberField F] in
private theorem cast_mem_vars_pow_of_taylor_congr_zero {a : ℕ} {P : MvPolynomial (Fin r) ℤ}
    (hP : polynomial_congruence a (taylor_hom_subst s P) 0) : cast_integer_polynomial s P ∈ idealOfVars (Fin r) F ^ a := by
  rw [mem_pow_idealOfVars_iff']
  intro x hx
  rw [cast_integer_polynomial_eq_map_taylor, coeff_map, hP x hx]
  simp

private theorem cast_mem_vars_pow_of_witt_constraints {k : ℕ} {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ witt_constraint_polynomials s ^ k) :
    cast_integer_polynomial s P ∈ idealOfVars (Fin r) F ^ k := by
  have hle : Ideal.map (cast_integer_polynomial s) (witt_constraint_polynomials s) ≤ idealOfVars (Fin r) F := by
    rw [Ideal.map_le_iff_le_comap]
    intro Q hQ
    rw [Ideal.mem_comap, ← pow_one (idealOfVars (Fin r) F), mem_pow_idealOfVars_iff']
    intro x hx
    have hx0 : x = 0 := by simpa [Finsupp.degree_eq_zero_iff] using Nat.lt_one_iff.1 hx
    rw [hx0, cast_polynomial_coeff_zero, ← mem_witt_constraints_iff]
    exact hQ
  have := Ideal.mem_map_of_mem (cast_integer_polynomial s) hP
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono hle k this

private theorem corner_bounds_linear_part {g : MvPolynomial (Fin r) ℤ} (hg : g ∈ witt_constraint_polynomials s) :
    SquareCornerBounds (idealOfVars (Fin r) F) 1 (cast_integer_polynomial s g) (cast_integer_polynomial_1 s g) := by
  classical
  constructor
  · rw [pow_one]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  · rw [mem_pow_idealOfVars_iff']
    intro x hx
    rcases eq_zero_or_single_of_degree_lt_two x hx with rfl | ⟨k, rfl⟩
    · rw [coeff_sub, cast_polynomial_coeff_zero, (mem_witt_constraints_iff s g).1 hg]
      simp [cast_integer_polynomial_1, coeff_C_mul, coeff_X]
    · simp [cast_integer_polynomial_1, coeff_C_mul, coeff_X, Finsupp.single_left_inj]

omit [NumberField F] in
private theorem corner_bounds_constant_part (c : MvPolynomial (Fin r) ℤ) :
    SquareCornerBounds (idealOfVars (Fin r) F) 0 (cast_integer_polynomial s c) (C (polynomial_eval_hom s c)) := by
  refine ⟨by simp, ?_⟩
  rw [zero_add, mem_pow_idealOfVars_iff']
  intro x hx
  have hx0 : x = 0 := by simpa [Finsupp.degree_eq_zero_iff] using Nat.lt_one_iff.1 hx
  rw [hx0, coeff_sub, cast_polynomial_coeff_zero, coeff_zero_C, sub_self]


private theorem taylor_substitution_of_scaled_coordinates {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, polynomial_congruence 2 (taylor_hom_subst s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ witt_constraint_polynomials s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ witt_constraint_polynomials s)
    (htf : ∀ P ∈ witt_constraint_polynomials s, t * P ∈ Ideal.span (Set.range f)) :
    ∃ σ : MvPolynomial (Fin r) F →ₐ[F] MvPolynomial (Fin r) F,
      (∀ i, σ (X i) ∈ idealOfVars (Fin r) F) ∧ ∀ j, σ (cast_integer_polynomial_1 s (f j)) = X j := by
  classical
  set c : F := polynomial_eval_hom s t * ((δ : 𝓞 F) : F) with h_arg_3144
  have hc : c ≠ 0 := mul_ne_zero (fun h => ht ((mem_witt_constraints_iff s t).2 h)) (by simpa using hδ)
  have height_bihomogeneous_le : ∀ i, ∃ g : Fin r → MvPolynomial (Fin r) ℤ, ∀ k,
      ∑ j, polynomial_eval_hom s (g j) * (cast_integer_polynomial s (f j)).coeff (Finsupp.single k 1) =
        if i = k then c else 0 := by
    intro i
    obtain ⟨P, hP⟩ := hdiff i
    have hcoeff : ∀ μ : Fin r →₀ ℕ, μ.degree < 2 →
        (cast_integer_polynomial s P).coeff μ = (C ((δ : 𝓞 F) : F) * X i : MvPolynomial (Fin r) F).coeff μ := by
      intro μ hμ
      rw [cast_integer_polynomial_eq_map_taylor, coeff_map, hP μ hμ, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X]
      split_ifs <;> simp
    have h_mem_2304 : P ∈ witt_constraint_polynomials s := by
      rw [mem_witt_constraints_iff, ← cast_polynomial_coeff_zero, hcoeff 0 (by simp)]
      simp [coeff_C_mul, coeff_X]
    obtain ⟨g, hg⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (htf P h_mem_2304)
    refine ⟨g, fun k => ?_⟩
    have h1 := congrArg (fun Q => (cast_integer_polynomial s Q).coeff (Finsupp.single k 1)) hg
    simp only [map_sum, map_mul, coeff_sum, coeff_linear_mul, cast_polynomial_coeff_zero,
      (mem_witt_constraints_iff s _).1 (hf _), (mem_witt_constraints_iff s P).1 h_mem_2304, mul_zero, add_zero] at h1
    rw [h1, hcoeff _ (by simp), coeff_C_mul, coeff_X]
    by_cases hik : i = k
    · subst hik; simp [h_arg_3144, mul_comm]
    · have eva_108 : Finsupp.single i 1 ≠ Finsupp.single k 1 :=
        fun h => hik (Finsupp.single_left_inj one_ne_zero |>.1 h)
      simp [hik, eva_108]
  choose g hg using height_bihomogeneous_le
  let B : Matrix (Fin r) (Fin r) F :=
    Matrix.of fun j k => (cast_integer_polynomial s (f j)).coeff (Finsupp.single k 1)
  let H : Matrix (Fin r) (Fin r) F := Matrix.of fun i j => c⁻¹ * polynomial_eval_hom s (g i j)
  have h_le_2196 : H * B = 1 := by
    ext i k
    simp only [Matrix.mul_apply, H, B, Matrix.of_apply, mul_assoc, ← Finset.mul_sum, hg,
      Matrix.one_apply]
    split_ifs <;> simp [hc]
  have h_lt_921 : B * H = 1 := mul_eq_one_comm.1 h_le_2196
  refine ⟨aeval fun i => ∑ k, C (H i k) * X k, fun i => ?_, fun j => ?_⟩
  · rw [aeval_X]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  · have h_loc_20304 : ∀ k, ∑ i, B j i * H i k = if j = k then 1 else 0 := fun k => by
      have := congrFun (congrFun h_lt_921 j) k
      rwa [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [cast_integer_polynomial_1, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    calc ∑ i, C (B j i) * ∑ k, C (H i k) * X k = ∑ k, C (∑ i, B j i * H i k) * X k := by
          simp only [Finset.mul_sum, map_sum, Finset.sum_mul, map_mul, mul_assoc]
          rw [Finset.sum_comm]
      _ = X j := by simp [h_loc_20304]

private theorem witt_constraint_differential_criterion {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, polynomial_congruence 2 (taylor_hom_subst s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ witt_constraint_polynomials s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ witt_constraint_polynomials s)
    (htf : ∀ P ∈ witt_constraint_polynomials s, t * P ∈ Ideal.span (Set.range f)) (n : ℕ)
    (W : MvPolynomial (Fin r) (MvPolynomial (Fin r) ℤ)) (hW : ∀ d, W.coeff d ≠ 0 → d.degree = n)
    (h_loc_11380 : cast_integer_polynomial s (aeval f W) ∈ idealOfVars (Fin r) F ^ (n + 1)) :
    aeval f W ∈ witt_constraint_polynomials s ^ (n + 1) := by
  classical
  obtain ⟨σ, h_loc_23703, h_loc_13210⟩ := taylor_substitution_of_scaled_coordinates s hδ hdiff hf ht htf
  set V : MvPolynomial (Fin r) F := map (polynomial_eval_hom s) W with h_arg_11849
  have h_loc_19040 : cast_integer_polynomial s (aeval f W) - aeval (cast_integer_polynomial_1 s ∘ f) V ∈
      idealOfVars (Fin r) F ^ (n + 1) := by
    have e1 : cast_integer_polynomial s (aeval f W) =
        ∑ d ∈ W.support, cast_integer_polynomial s (W.coeff d) * ∏ i, cast_integer_polynomial s (f i) ^ d i := by
      rw [aeval_def, eval₂_comp_left, eval₂_eq']
      simp
    have e2 : aeval (cast_integer_polynomial_1 s ∘ f) V =
        ∑ d ∈ W.support, C (polynomial_eval_hom s (W.coeff d)) * ∏ i, cast_integer_polynomial_1 s (f i) ^ d i := by
      rw [h_arg_11849, aeval_def, eval₂_map, eval₂_eq']
      simp
    rw [e1, e2, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun d hd => ?_
    have exists_weighted_homogeneous_monic_relation := hW d (mem_support_iff.1 hd)
    have h := (corner_bounds_constant_part s (W.coeff d)).mul (SquareCornerBounds.witt_filtration_finset_prod Finset.univ d
      (fun i => cast_integer_polynomial s (f i) ^ d i) (fun i => cast_integer_polynomial_1 s (f i) ^ d i)
      fun i _ => by simpa using (corner_bounds_linear_part s (hf i)).pow (d i))
    rw [zero_add, ← Finsupp.degree_eq_sum, exists_weighted_homogeneous_monic_relation] at h
    exact h.2
  have hV : aeval (cast_integer_polynomial_1 s ∘ f) V ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have := Ideal.sub_mem _ h_loc_11380 h_loc_19040
    rwa [sub_sub_cancel] at this
  have h_le_1695 : σ (aeval (cast_integer_polynomial_1 s ∘ f) V) = V := by
    rw [← AlgHom.comp_apply, comp_aeval]
    simp only [Function.comp_apply, h_loc_13210]
    exact aeval_X_left_apply V
  have h_loc_19032 : Ideal.map σ (idealOfVars (Fin r) F) ≤ idealOfVars (Fin r) F := by
    rw [Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact h_loc_23703 i
  have h_mem_291 : V ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have := Ideal.mem_map_of_mem σ hV
    rw [Ideal.map_pow, h_le_1695] at this
    exact Ideal.pow_right_mono h_loc_19032 _ this
  have hcoeff : ∀ d, W.coeff d ∈ witt_constraint_polynomials s := by
    intro d
    by_cases h0 : W.coeff d = 0
    · rw [h0]; exact Ideal.zero_mem _
    rw [mem_witt_constraints_iff]
    have := (mem_pow_idealOfVars_iff' _ _).1 h_mem_291 d (by rw [hW d h0]; omega)
    rwa [h_arg_11849, coeff_map] at this
  rw [aeval_def, eval₂_eq']
  refine Ideal.sum_mem _ fun d hd => ?_
  rw [pow_succ', Algebra.algebraMap_self, RingHom.id_apply]
  refine Ideal.mul_mem_mul (hcoeff d) ?_
  rw [← hW d (mem_support_iff.1 hd), Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hf i) _

private theorem witt_constraint_differential_estimate {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, polynomial_congruence 2 (taylor_hom_subst s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ witt_constraint_polynomials s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ witt_constraint_polynomials s)
    (htf : ∀ P ∈ witt_constraint_polynomials s, t * P ∈ Ideal.span (Set.range f)) (n : ℕ)
    {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ witt_constraint_polynomials s ^ n)
    (h_loc_11712 : cast_integer_polynomial s P ∈ idealOfVars (Fin r) F ^ (n + 1)) :
    t ^ n * P ∈ witt_constraint_polynomials s ^ (n + 1) := by
  classical
  let ψ : MvPolynomial (Fin r) (MvPolynomial (Fin r) ℤ) →ₐ[MvPolynomial (Fin r) ℤ]
    MvPolynomial (Fin r) ℤ := aeval f
  have hK : Ideal.map ψ (idealOfVars (Fin r) (MvPolynomial (Fin r) ℤ)) =
      Ideal.span (Set.range f) := by
    rw [idealOfVars, Ideal.map_span, ← Set.range_comp]
    congr 2
    funext i
    simp [ψ]
  have hKI : Ideal.span (Set.range f) ≤ witt_constraint_polynomials s := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hf i
  have height_comparison_of_auxiliary_hypotheses : t ^ n * P ∈ Ideal.span (Set.range f) ^ n := by
    have h1 : Ideal.span {t} * witt_constraint_polynomials s ≤ Ideal.span (Set.range f) :=
      Ideal.span_singleton_mul_le_iff.2 htf
    have h2 : t ^ n * P ∈ Ideal.span {t} ^ n * witt_constraint_polynomials s ^ n :=
      Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) n) hP
    rw [← mul_pow] at h2
    exact Ideal.pow_right_mono h1 n h2
  rw [← hK, ← Ideal.map_pow] at height_comparison_of_auxiliary_hypotheses
  have hsurj : Function.Surjective ψ := fun a => ⟨C a, by simp [ψ]⟩
  obtain ⟨W, hW, h_inj_58⟩ := (Ideal.mem_map_iff_of_surjective ψ hsurj).1 height_comparison_of_auxiliary_hypotheses
  set W' := homogeneousComponent n W with h_arg_4289
  have h_mem_588 : W - W' ∈ idealOfVars (Fin r) (MvPolynomial (Fin r) ℤ) ^ (n + 1) := by
    rw [mem_pow_idealOfVars_iff']
    intro x hx
    rw [coeff_sub, h_arg_4289, coeff_homogeneousComponent]
    split_ifs with h
    · exact sub_self _
    · rw [(mem_pow_idealOfVars_iff' _ _).1 hW x (by omega), sub_zero]
  have h_mem_2527 : ψ (W - W') ∈ witt_constraint_polynomials s ^ (n + 1) := by
    have := Ideal.mem_map_of_mem ψ h_mem_588
    rw [Ideal.map_pow, hK] at this
    exact Ideal.pow_right_mono hKI _ this
  have h_ne_zero_588 : ∀ d, W'.coeff d ≠ 0 → d.degree = n := by
    intro d hd
    rw [h_arg_4289, coeff_homogeneousComponent] at hd
    by_contra h
    exact hd (by simp [h])
  have hsplit : ψ W = ψ W' + ψ (W - W') := by rw [← map_add, add_sub_cancel]
  have h_mem_1480 : cast_integer_polynomial s (ψ W') ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have e : ψ W' = t ^ n * P - ψ (W - W') := by rw [← h_inj_58, hsplit, add_sub_cancel_right]
    rw [e, map_sub, map_mul]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h_loc_11712) (cast_mem_vars_pow_of_witt_constraints s h_mem_2527)
  rw [← h_inj_58, hsplit]
  exact Ideal.add_mem _ (witt_constraint_differential_criterion s hδ hdiff hf ht htf n W' h_ne_zero_588 h_mem_1480) h_mem_2527

end Expansion

theorem arithmetic_polynomial_hypothesis_holds_1 : arithmetic_matrix_of_polynomial_conditions := by
  intro h_loc_10339 F _ _ r a s δ hδ hsurj hdiff P hP
  induction a generalizing P with
  | zero => simp
  | succ n ih =>
    have h_mem_1963 : P ∈ witt_constraint_polynomials s ^ n := ih P fun μ hμ => hP μ (by omega)
    have h_loc_11712 := cast_mem_vars_pow_of_taylor_congr_zero s hP
    by_contra hnot
    have blo_104 : (witt_constraint_polynomials s ^ (n + 1)).colon {P} ≠ ⊤ := by
      intro h
      have h1 : (1 : MvPolynomial (Fin r) ℤ) ∈ (witt_constraint_polynomials s ^ (n + 1)).colon {P} :=
        h ▸ Submodule.mem_top
      rw [Submodule.mem_colon_singleton, one_smul] at h1
      exact hnot h1
    obtain ⟨M, hM, h_loc_2800⟩ := Ideal.exists_le_maximal _ blo_104
    by_cases hIM : witt_constraint_polynomials s ≤ M
    · obtain ⟨f, hf, t, h_le_2318, htf⟩ := h_loc_10339 F r s M hsurj hM hIM
      have hmem := witt_constraint_differential_estimate s hδ hdiff hf (fun h => h_le_2318 (hIM h)) htf n h_mem_1963 h_loc_11712
      have : t ^ n ∈ M := h_loc_2800 (Submodule.mem_colon_singleton.2 (by rwa [smul_eq_mul]))
      exact h_le_2318 (hM.isPrime.mem_of_pow_mem n this)
    · obtain ⟨u, hu, h_mem_1160⟩ := Set.not_subset.1 hIM
      have : u ^ (n + 1) ∈ (witt_constraint_polynomials s ^ (n + 1)).colon {P} :=
        Submodule.mem_colon_singleton.2
          (by rw [smul_eq_mul]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hu _))
      exact h_mem_1160 (hM.isPrime.mem_of_pow_mem _ (h_loc_2800 this))

end w_arith.AllDegreesForm_1
