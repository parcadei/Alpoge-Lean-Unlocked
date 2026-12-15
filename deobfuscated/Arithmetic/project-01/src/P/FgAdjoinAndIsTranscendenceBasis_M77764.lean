module
public import P.DerivationEvaluationChainRule_M86687

@[expose] public section


noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses
open Fintype (card)

namespace intermediate_field_polynomial_condition_16

theorem sum_smul_derivation_apply_1 {K : Type} [Field K] [CharZero K] {ι : Type} (u : Finset ι) (g : ι → K)
    (δ : ι → Derivation ℚ K K) (x : K) : (∑ i ∈ u, g i • δ i) x = ∑ i ∈ u, g i * δ i x := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
      Derivation.smul_apply, smul_eq_mul]

theorem exists_derivation_extension_of_formally_etale (projection_mul_transport_absorb : FieldExtensionData.valuation_compatibility_with_absolute_values) (ring_hom_ext_of_surjective_mod : FieldExtensionData.absolute_value_valuation_condition_1)
    {Ω L : Type} [Field Ω] [CharZero Ω] [Field L] [CharZero L] [Algebra Ω L] {ι : Type} (T : ι → L)
    (hT : AlgebraicIndependent Ω T) (κ : IntermediateField ℚ Ω) (hfg : κ.FG) (D : Derivation ℚ κ κ) :
    ∃ D' : Derivation ℚ L L, (∀ x : κ, D' (algebraMap κ L x) = algebraMap κ L (D x)) ∧ ∀ j, D' (T j) = 0 := by
  classical
  have : Algebra.EssFiniteType ℚ κ := IntermediateField.essFiniteType_iff.2 hfg
  obtain ⟨B, hB⟩ := exists_finset_isTranscendenceBasis ℚ κ
  have h_le_8495 : AlgebraicIndependent κ T := hT.restrictScalars (algebraMap κ Ω).injective
  have hind : AlgebraicIndependent ℚ (Sum.elim T (algebraMap κ L ∘ (Subtype.val : B → κ))) :=
    hB.1.sumElim_comp h_le_8495
  set f := Sum.elim T (algebraMap κ L ∘ (Subtype.val : B → κ)) with hf
  have hfinj : Function.Injective f := hind.injective
  obtain ⟨U, hU, h_mem_1589⟩ := exists_isTranscendenceBasis_superset hind.to_subtype_range
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ L) (Subtype.val : U → L) :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ _).1 h_mem_1589
  obtain ⟨δ, -, hδ⟩ := projection_mul_transport_absorb L ⊥ U Subtype.val hbot
  have hfU : ∀ a, f a ∈ U := fun a => hU ⟨a, rfl⟩
  let D' : Derivation ℚ L L := ∑ b : B, algebraMap κ L (D b) • δ ⟨f (Sum.inr b), hfU _⟩
  have hD' : ∀ a, D' (f a) = ∑ b : B, algebraMap κ L (D b) * if Sum.inr b = a then 1 else 0 := by
    intro a
    simp only [D', sum_smul_derivation_apply_1]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show f a = ((⟨f a, hfU a⟩ : U) : L) from rfl, hδ]
    congr 1
    exact if_congr (by rw [Subtype.mk.injEq, hfinj.eq_iff]) rfl rfl
  have hκ : ∀ b : B, D' (algebraMap κ L b) = algebraMap κ L (D b) := by
    intro b
    simpa [hf] using hD' (Sum.inr b)
  refine ⟨D', ?_, fun j => by simpa [hf] using hD' (Sum.inl j)⟩
  let d₁ : Derivation ℚ κ L := Derivation.mk' (D'.toLinearMap ∘ₗ (IsScalarTower.toAlgHom ℚ κ L).toLinearMap)
    (fun a b => by simp [Algebra.smul_def, Derivation.leibniz])
  let d₂ : Derivation ℚ κ L := (Algebra.linearMap κ L).compDer D
  have house_zero_2 : d₁ - d₂ = 0 := by
    refine ring_hom_ext_of_surjective_mod κ ⊥ L B Subtype.val ((Algebra.IsIntegral.isTranscendenceBasis_iff ℚ _).1 hB) _ (fun x hx => ?_)
      (fun b => ?_)
    · obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ q
    · simpa [d₁, d₂, sub_eq_zero] using hκ b
  intro x
  simpa [d₁, d₂, sub_eq_zero] using congrArg (fun d : Derivation ℚ κ L => d x) house_zero_2

end intermediate_field_polynomial_condition_16

namespace intermediate_field_polynomial_condition_16

theorem derivation_mv_polynomial_aeval {L ι : Type} [Field L] [CharZero L] [Fintype ι] [DecidableEq ι] (d : Derivation ℚ L L)
    (x : ι → L) (q : MvPolynomial ι ℤ) : d (aeval x q) = ∑ l, aeval x (pderiv l q) * d (x l) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_X, map_add,
      add_mul, Finset.sum_add_distrib, smul_eq_mul, Finset.mul_sum]
    simp [Pi.single_apply, mul_comm, mul_left_comm]

theorem extended_substitution_descent (h_le_7000 : derivation_evaluation_chain_rule_1) {γ σ L : Type} [Fintype γ] [Fintype σ] [DecidableEq σ]
    [Field L] [CharZero L] {s r : ℕ} (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
    (c : γ → L) (t : Fin s → L) (ϑ : L) (z : γ → L) (d : Derivation ℚ L L) (hc : ∀ k, d (c k) = z k)
    (ht : ∀ j, d (t j) = 0) (hreg : 𝒮.Regular_1 c t ϑ) (hρ : ∀ i, aeval (𝒮.exists_geometric_bound_of_generators c t ϑ) (ρ i) = 0) :
    𝒮.integral_parameter_condition ρ c t ϑ z := by
  obtain ⟨hW, hW', hx⟩ := hreg
  have homogeneous_component_mem_move : Sum.elim (d.restrictScalars ℤ ∘ c) (d.restrictScalars ℤ ∘ t) = Sum.elim z 0 := by
    funext k
    cases k with
    | inl k => simp [hc]
    | inr j => simp [ht]
  have hs : ∀ f, d (eval_polynomial_mv_polynomial c t ϑ f) = 𝒮.finsum_over_fiber_eq_base_add_ite c t ϑ (Sum.elim z 0) f := fun f => by
    simpa [homogeneous_component_mem_move] using h_le_7000 γ σ L s r 𝒮 (d.restrictScalars ℤ) c t ϑ f hW hW'
  have h_loc_18213 : ∀ l, d (𝒮.exists_geometric_bound_of_generators c t ϑ l) = 𝒮.exists_geometric_bound_of_generators c t ϑ l * 𝒮.extended_substitution c t ϑ (Sum.elim z 0) l := by
    intro l
    obtain ⟨hA, hB⟩ := div_ne_zero_iff.1 (hx l)
    simp only [MonicPolynomialSystem.exists_geometric_bound_of_generators, MonicPolynomialSystem.extended_substitution, Derivation.leibniz_div, hs, smul_eq_mul]
    field_simp
  intro i
  have h := congrArg d (hρ i)
  rw [derivation_mv_polynomial_aeval, map_zero] at h
  simpa [h_loc_18213] using h

end intermediate_field_polynomial_condition_16

namespace intermediate_field_polynomial_condition_16
variable {Ω : Type} [Field Ω] {s : ℕ}

def specialise_1 {S : Type} [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S) :
    Polynomial (MvPolynomial (Fin s) Ω) →+* S :=
  Polynomial.eval₂RingHom (aeval t).toRingHom ϑ

variable (Ω s) in
abbrev integral_extension_space : Type 1 := ∀ (S : Type) [Field S] [Algebra Ω S], (Fin s → S) → S → S

def coordinate_approximation_bound (u : Polynomial (MvPolynomial (Fin s) Ω)) (e : integral_extension_space Ω s) : Prop :=
  ∃ (n : ℕ) (p : Polynomial (MvPolynomial (Fin s) Ω)), ∀ (S : Type) [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S),
    specialise_1 t ϑ u ≠ 0 → specialise_1 t ϑ u ^ n * e S t ϑ = specialise_1 t ϑ p

namespace coordinate_approximation_bound
variable {u : Polynomial (MvPolynomial (Fin s) Ω)} {e e' : integral_extension_space Ω s}

theorem specialise_1 (p : Polynomial (MvPolynomial (Fin s) Ω)) :
    coordinate_approximation_bound u fun _ _ _ t ϑ => intermediate_field_polynomial_condition_16.specialise_1 t ϑ p :=
  ⟨0, p, fun _ _ _ _ _ _ => by simp⟩

theorem congr (h : coordinate_approximation_bound u e) (h' : ∀ (S : Type) [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S),
    intermediate_field_polynomial_condition_16.specialise_1 t ϑ u ≠ 0 → e' S t ϑ = e S t ϑ) : coordinate_approximation_bound u e' := by
  obtain ⟨n, p, hp⟩ := h
  exact ⟨n, p, fun S _ _ t ϑ hu => by rw [h' S t ϑ hu, hp S t ϑ hu]⟩

theorem power_series_condition_map (a : ℤ) : coordinate_approximation_bound u fun S _ _ _ _ => (a : S) :=
  (coordinate_approximation_bound.specialise_1 (a : Polynomial (MvPolynomial (Fin s) Ω))).congr fun S _ _ t ϑ _ => by simp

theorem add (h : coordinate_approximation_bound u e) (h' : coordinate_approximation_bound u e') : coordinate_approximation_bound u fun S _ _ t ϑ => e S t ϑ + e' S t ϑ := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨n', p', hp'⟩ := h'
  refine ⟨n + n', p * u ^ n' + p' * u ^ n, fun S _ _ t ϑ hu => ?_⟩
  rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hp S t ϑ hu, ← hp' S t ϑ hu]
  ring

theorem fg_adjoin_and_is_transcendence_basis (h : coordinate_approximation_bound u e) (h' : coordinate_approximation_bound u e') : coordinate_approximation_bound u fun S _ _ t ϑ => e S t ϑ - e' S t ϑ := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨n', p', hp'⟩ := h'
  refine ⟨n + n', p * u ^ n' - p' * u ^ n, fun S _ _ t ϑ hu => ?_⟩
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, ← hp S t ϑ hu, ← hp' S t ϑ hu]
  ring

theorem mul (h : coordinate_approximation_bound u e) (h' : coordinate_approximation_bound u e') : coordinate_approximation_bound u fun S _ _ t ϑ => e S t ϑ * e' S t ϑ := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨n', p', hp'⟩ := h'
  refine ⟨n + n', p * p', fun S _ _ t ϑ hu => ?_⟩
  rw [map_mul, ← hp S t ϑ hu, ← hp' S t ϑ hu]
  ring

theorem hol_100 (h : coordinate_approximation_bound u e) (v : Polynomial (MvPolynomial (Fin s) Ω)) (hvu : v ∣ u) :
    coordinate_approximation_bound u fun S _ _ t ϑ => e S t ϑ / intermediate_field_polynomial_condition_16.specialise_1 t ϑ v := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨w, hu⟩ := hvu
  refine ⟨n + 1, p * w, fun S _ _ t ϑ hu' => ?_⟩
  have wed_100 : intermediate_field_polynomial_condition_16.specialise_1 t ϑ v ≠ 0 := by
    rw [hu, map_mul] at hu'
    exact left_ne_zero_of_mul hu'
  rw [map_mul, ← hp S t ϑ hu', hu, map_mul]
  field_simp
  ring

theorem pol_100 {ι : Type} (F : Finset ι) (e : ι → integral_extension_space Ω s) (h : ∀ i, coordinate_approximation_bound u (e i)) :
    coordinate_approximation_bound u fun S _ _ t ϑ => ∑ i ∈ F, e i S t ϑ := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using power_series_condition_map (u := u) 0
  | insert a F ha ih => simpa [Finset.sum_insert ha] using (h a).add ih

theorem aeval {ι : Type} (q : MvPolynomial ι ℤ) (x : ι → integral_extension_space Ω s) (h : ∀ l, coordinate_approximation_bound u (x l)) :
    coordinate_approximation_bound u fun S _ _ t ϑ => MvPolynomial.aeval (fun l => x l S t ϑ) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using power_series_condition_map (u := u) a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p l hp => simpa using hp.mul (h l)

end coordinate_approximation_bound
end intermediate_field_polynomial_condition_16

namespace intermediate_field_polynomial_condition_16
variable {γ σ Ω : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] {s r : ℕ}

def matrix_substitution (c : γ → Ω) : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) Ω :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun k => C (c k)) X)

omit [Fintype γ] in
theorem specialise_map_matrix_substitution (c : γ → Ω) {S : Type} [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S)
    (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    specialise_1 t ϑ (h.map (matrix_substitution c)) = eval_polynomial_mv_polynomial (algebraMap Ω S ∘ c) t ϑ h := by
  simp only [specialise_1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, eval_polynomial_mv_polynomial]
  congr 1
  refine MvPolynomial.ringHom_ext (fun a => by simp) (fun k => ?_)
  cases k <;> simp [matrix_substitution, eval_nested_mv_polynomial]

def exists_denominator_of_polynomial_relation (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → Ω) : Polynomial (MvPolynomial (Fin s) Ω) :=
  (Polynomial.derivative 𝒮.W).map (matrix_substitution c) * ∏ l, ((𝒮.A l).map (matrix_substitution c) * 𝒮.B.map (matrix_substitution c))

omit [Fintype γ] [DecidableEq σ] in
theorem map_quadratic_form (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → Ω) {S : Type} [Field S] [Algebra Ω S] (t : Fin s → S)
    (ϑ : S) : 𝒮.Regular_1 (algebraMap Ω S ∘ c) t ϑ ↔
      specialise_1 t ϑ (𝒮.W.map (matrix_substitution c)) = 0 ∧ specialise_1 t ϑ (exists_denominator_of_polynomial_relation 𝒮 c) ≠ 0 := by
  simp [MonicPolynomialSystem.Regular_1, MonicPolynomialSystem.exists_geometric_bound_of_generators, exists_denominator_of_polynomial_relation, specialise_map_matrix_substitution, Finset.prod_ne_zero_iff]

def witt_coordinate_matrix_lift_1 (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c z : γ → Ω) (i : Fin r) :
    integral_extension_space Ω s := fun S _ _ t ϑ => ∑ l, MvPolynomial.aeval (𝒮.exists_geometric_bound_of_generators (algebraMap Ω S ∘ c) t ϑ) (pderiv l (ρ i)) *
      (𝒮.exists_geometric_bound_of_generators (algebraMap Ω S ∘ c) t ϑ l * 𝒮.extended_substitution (algebraMap Ω S ∘ c) t ϑ (Sum.elim (algebraMap Ω S ∘ z) 0) l)

omit [Fintype γ] [DecidableEq σ] in
theorem nested_evaluation_denominator_relation (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → Ω) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    coordinate_approximation_bound (exists_denominator_of_polynomial_relation 𝒮 c) fun S _ _ t ϑ => eval_polynomial_mv_polynomial (algebraMap Ω S ∘ c) t ϑ h :=
  (coordinate_approximation_bound.specialise_1 (h.map (matrix_substitution c))).congr fun _ _ _ t ϑ _ => (specialise_map_matrix_substitution c t ϑ h).symm

omit [Fintype γ] [DecidableEq σ] in
theorem denominator_relation_and_divisibility (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → Ω) (l : σ ⊕ Fin r) :
    (𝒮.A l).map (matrix_substitution c) ∣ exists_denominator_of_polynomial_relation 𝒮 c ∧ 𝒮.B.map (matrix_substitution c) ∣ exists_denominator_of_polynomial_relation 𝒮 c := by
  have h := Finset.dvd_prod_of_mem (fun l => (𝒮.A l).map (matrix_substitution c) * 𝒮.B.map (matrix_substitution c))
    (Finset.mem_univ l)
  exact ⟨((dvd_mul_right _ _).trans h).trans (dvd_mul_left _ _),
    ((dvd_mul_left _ _).trans h).trans (dvd_mul_left _ _)⟩

omit [Fintype γ] [DecidableEq σ] in
theorem geometric_generator_bound (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → Ω) (l : σ ⊕ Fin r) :
    coordinate_approximation_bound (exists_denominator_of_polynomial_relation 𝒮 c) fun S _ _ t ϑ => 𝒮.exists_geometric_bound_of_generators (algebraMap Ω S ∘ c) t ϑ l :=
  ((nested_evaluation_denominator_relation 𝒮 c (𝒮.A l)).hol_100 _ (denominator_relation_and_divisibility 𝒮 c l).2).congr fun _ _ _ t ϑ _ => by
    rw [specialise_map_matrix_substitution]; rfl

omit [DecidableEq σ] in
theorem fiber_sum_specialization (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c z : γ → Ω) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    coordinate_approximation_bound (exists_denominator_of_polynomial_relation 𝒮 c) fun S _ _ t ϑ =>
      𝒮.finsum_over_fiber_eq_base_add_ite (algebraMap Ω S ∘ c) t ϑ (Sum.elim (algebraMap Ω S ∘ z) 0) f := by
  have hz : ∀ k : γ ⊕ Fin s, coordinate_approximation_bound (exists_denominator_of_polynomial_relation 𝒮 c) fun S _ _ _ _ => Sum.elim (algebraMap Ω S ∘ z) 0 k := fun k =>
    (coordinate_approximation_bound.specialise_1 (Polynomial.C (MvPolynomial.C (Sum.elim z 0 k)))).congr fun _ _ _ t ϑ _ => by
      cases k <;> simp [specialise_1]
  have hd : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), coordinate_approximation_bound (exists_denominator_of_polynomial_relation 𝒮 c) fun S _ _ t ϑ =>
      ∑ k : γ ⊕ Fin s, Sum.elim (algebraMap Ω S ∘ z) 0 k *
        eval_polynomial_mv_polynomial (algebraMap Ω S ∘ c) t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b)) := fun h =>
    coordinate_approximation_bound.pol_100 _ _ fun k => (hz k).mul (nested_evaluation_denominator_relation 𝒮 c _)
  have hW' := (dvd_mul_right ((Polynomial.derivative 𝒮.W).map (matrix_substitution c)) _ : _ ∣ exists_denominator_of_polynomial_relation 𝒮 c)
  refine ((hd f).fg_adjoin_and_is_transcendence_basis (((nested_evaluation_denominator_relation 𝒮 c (Polynomial.derivative f)).mul (hd 𝒮.W)).hol_100 _ hW')).congr
    fun _ _ _ t ϑ _ => ?_
  simp only [MonicPolynomialSystem.finsum_over_fiber_eq_base_add_ite, specialise_map_matrix_substitution]

omit [DecidableEq σ] in
theorem extended_substitution_map_1 (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c z : γ → Ω) (l : σ ⊕ Fin r) :
    coordinate_approximation_bound (exists_denominator_of_polynomial_relation 𝒮 c) fun S _ _ t ϑ =>
      𝒮.extended_substitution (algebraMap Ω S ∘ c) t ϑ (Sum.elim (algebraMap Ω S ∘ z) 0) l :=
  (((fiber_sum_specialization 𝒮 c z (𝒮.A l)).hol_100 _ (denominator_relation_and_divisibility 𝒮 c l).1).fg_adjoin_and_is_transcendence_basis
    ((fiber_sum_specialization 𝒮 c z 𝒮.B).hol_100 _ (denominator_relation_and_divisibility 𝒮 c l).2)).congr fun _ _ _ t ϑ _ => by
      simp only [MonicPolynomialSystem.extended_substitution, specialise_map_matrix_substitution]

omit [DecidableEq σ] in
theorem lift_coeff_denominator (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c z : γ → Ω)
    (i : Fin r) : coordinate_approximation_bound (exists_denominator_of_polynomial_relation 𝒮 c) (witt_coordinate_matrix_lift_1 𝒮 ρ c z i) :=
  coordinate_approximation_bound.pol_100 _ _ fun l => (coordinate_approximation_bound.aeval _ _ (geometric_generator_bound 𝒮 c)).mul
    ((geometric_generator_bound 𝒮 c l).mul (extended_substitution_map_1 𝒮 c z l))

end intermediate_field_polynomial_condition_16

namespace intermediate_field_polynomial_condition_16

theorem specialise_eq_aeval {Ω : Type} [Field Ω] {s : ℕ} (ϑ : AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))
    (p : Polynomial (MvPolynomial (Fin s) Ω)) :
    specialise_1 (fun j => algebraMap (MvPolynomial (Fin s) Ω) _ (X j)) ϑ p = Polynomial.aeval ϑ p := by
  rw [Polynomial.aeval_def, specialise_1, Polynomial.coe_eval₂RingHom]
  congr 1
  exact congrArg AlgHom.toRingHom
    (MvPolynomial.aeval_unique (IsScalarTower.toAlgHom Ω (MvPolynomial (Fin s) Ω) _)).symm

theorem specialise_generic_coordinates (Ω : Type) [Field Ω] (s : ℕ) : AlgebraicIndependent Ω
    fun j : Fin s => algebraMap (MvPolynomial (Fin s) Ω) (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))
      (X j) := by
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin s) Ω)
      (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin s) Ω) (FractionRing (MvPolynomial (Fin s) Ω)), RingHom.coe_comp]
    exact (algebraMap (FractionRing (MvPolynomial (Fin s) Ω))
      (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))).injective.comp (IsFractionRing.injective _ _)
  exact (MvPolynomial.algebraicIndependent_X (Fin s) Ω).map'
    (f := IsScalarTower.toAlgHom Ω (MvPolynomial (Fin s) Ω) (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω))))
    hinj

end intermediate_field_polynomial_condition_16

open intermediate_field_polynomial_condition_16 in
theorem intermediate_field_integrality_10 : intermediate_field_relation_condition_4 := by
  intro projection_mul_transport_absorb ring_hom_ext_of_surjective_mod h_le_7000 hroots γ σ Ω _ _ _ _ _ _ s r 𝒮 ρ e c κ hc D hfg hvalid S' _ _ t ϑ hreg i
  let z : γ → Ω := fun k => (D ⟨c k, hc k⟩ : Ω)
  obtain ⟨n, p, hp⟩ := lift_coeff_denominator 𝒮 ρ c z i
  let L := AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω))
  let T : Fin s → L := fun j => algebraMap (MvPolynomial (Fin s) Ω) L (X j)
  obtain ⟨d, h_le_7366, h_loc_24193⟩ := exists_derivation_extension_of_formally_etale projection_mul_transport_absorb ring_hom_ext_of_surjective_mod T (specialise_generic_coordinates Ω s) κ hfg D
  have hgen : ∀ h_loc_19482 : L, Polynomial.aeval h_loc_19482 (𝒮.W.map (matrix_substitution c)) = 0 →
      Polynomial.aeval h_loc_19482 (p * exists_denominator_of_polynomial_relation 𝒮 c) = 0 := by
    intro h_loc_19482 hW
    rw [← specialise_eq_aeval] at hW ⊢
    by_cases hu : specialise_1 T h_loc_19482 (exists_denominator_of_polynomial_relation 𝒮 c) = 0
    · rw [map_mul, hu, mul_zero]
    have h_loc_13664 := (map_quadratic_form 𝒮 c T h_loc_19482).2 ⟨hW, hu⟩
    have htan := extended_substitution_descent h_le_7000 𝒮 ρ (algebraMap Ω L ∘ c) T h_loc_19482 (algebraMap Ω L ∘ z) d
      (fun k => by
        simpa [IsScalarTower.algebraMap_apply κ Ω L] using h_le_7366 ⟨c k, hc k⟩)
      h_loc_24193 h_loc_13664 (hvalid L T h_loc_19482 h_loc_13664).1 i
    have h := hp L T h_loc_19482 hu
    rw [show witt_coordinate_matrix_lift_1 𝒮 ρ c z i L T h_loc_19482 = 0 from htan, mul_zero] at h
    rw [map_mul, ← h, zero_mul]
  obtain ⟨hW, hu⟩ := (map_quadratic_form 𝒮 c t ϑ).1 hreg
  have hP := hroots Ω s _ _ (𝒮.monic.map _) hgen S' t ϑ hW
  have hp0 : specialise_1 t ϑ p = 0 := by
    have : specialise_1 t ϑ (p * exists_denominator_of_polynomial_relation 𝒮 c) = 0 := hP
    simpa [hu] using this
  have h := hp S' t ϑ hu
  rw [hp0] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hu)

end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages
