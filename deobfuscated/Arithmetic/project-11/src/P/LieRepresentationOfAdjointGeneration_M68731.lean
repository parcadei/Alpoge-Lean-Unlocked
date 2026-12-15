import P.WittCoefficientConditionOfVariables_M76233
import P.WittCongruencePreservedByEval_M60306

noncomputable section

namespace ExplicitBounds_1.PolynomialDifferential_3
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section h_arg_1607
variable {p : ℕ} [Fact p.Prime]

def witt_vector_filtration {S : Type} [CommRing S] (Φ : MultivariatePolynomial_2.Mri_100 S) (m : ℕ) : MultivariatePolynomial_2.Mri_100 (WittVector p S) where
  F γ := { carrier := {a | MultivariatePolynomial_2.witt_coefficient_condition Φ γ m a}
           zero_mem' := MultivariatePolynomial_2.witt_coefficient_condition.exists_bounded_local_ideal_expansion
           add_mem' := fun ha hb => MultivariatePolynomial_2.witt_coefficient_condition.add ha hb
           neg_mem' := fun ha => MultivariatePolynomial_2.witt_coefficient_condition.exi_106 ha }
  one := MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer
  mul := fun ha hb => MultivariatePolynomial_2.witt_coefficient_condition.mul ha hb

theorem monotone_induced_filtration {S : Type} [CommRing S] {Φ : MultivariatePolynomial_2.Mri_100 S} (hΦ : Monotone Φ.F) (m : ℕ) :
    Monotone (witt_vector_filtration (p := p) Φ m).F := fun _ _ h _ ha => MultivariatePolynomial_2.witt_coefficient_condition.mono hΦ ha h

def uniform_depth_filtration (p : ℕ) (S : Type) [CommRing S] (κ : Type) (n : ℕ) : MultivariatePolynomial_2.Mri_100 (Pol_101 S fun _ : κ => n) :=
  MultivariatePolynomial_2.weighted_polynomial_filtration_1 S fun v => -relation_term_weight_2 p v

omit [Fact p.Prime] in
private theorem weight_neg_eq_neg_weight {ι : Type} {dep : ι → ℕ} (a : Mat_100 dep) :
    Finsupp.weight (fun v : RelationTerm dep => -relation_term_weight_2 p v) a = -Finsupp.weight (relation_term_weight_2 p) a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_neg, Finset.sum_neg_distrib]

omit [Fact p.Prime] in
theorem atlas_polynomial_mem_level_zero {S κ : Type} [CommRing S] {n : ℕ} (P : Pol_101 S fun _ : κ => n) :
    P ∈ (uniform_depth_filtration p S κ n).F 0 := by
  refine MultivariatePolynomial_2.mem_weight_filtration_iff_1.2 fun a _ => ?_
  rw [weight_neg_eq_neg_weight, neg_nonpos]
  exact multi_index_weight_nonneg a

theorem degree_bound_mem_depth_filtration {S κ : Type} [CommRing S] [Finite κ] {m j : ℕ}
    {P : Pol_101 S fun _ : κ => m + 1} (h : P ∈ weighted_polynomial_submodule_1 p (fun _ : κ => m + 1) S 1 ((p : ℝ) ^ j / p ^ m)) :
    P ∈ (uniform_depth_filtration p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  refine MultivariatePolynomial_2.mem_weight_filtration_iff_1.2 fun a ha => ?_
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 : (p : ℝ) ^ j / p ^ m ≤ finrank_adjoin_le_card_of_galois_labels p 1 a :=
    (mem_restrictSupport_iff _).1 h (Finset.mem_coe.2 ha)
  have h2 : (p : ℝ) ^ j * p ≤ p * Finsupp.weight (relation_term_weight_2 p) a := by
    rw [← scaled_weight_eq_weights]
    calc (p : ℝ) ^ j * p = p ^ j / p ^ m * p ^ (m + 1) := by field_simp; ring
      _ ≤ finrank_adjoin_le_card_of_galois_labels p 1 a * p ^ (m + 1) := by gcongr
  have h3 : (p : ℝ) ^ j ≤ Finsupp.weight (relation_term_weight_2 p) a :=
    le_of_mul_le_mul_left (by linarith) hp
  have h4 : (p : ℤ) ^ j ≤ Finsupp.weight (relation_term_weight_2 p) a := by exact_mod_cast h3
  rw [weight_neg_eq_neg_weight]
  linarith

omit [Fact p.Prime] in
theorem witt_variable_coeff_mem_filtration {S κ : Type} [CommRing S] {m j : ℕ} (i : κ) (hj : j ≤ m) :
    (exists_universal_support_polynomial p (fun _ : κ => m + 1) S i).coeff j ∈ (uniform_depth_filtration p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  have h : (exists_universal_support_polynomial p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [exists_universal_support_polynomial, hj]
  rw [h]
  simpa [relation_term_weight_2, uniform_depth_filtration] using
    MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration (R := S) (fun v : RelationTerm (fun _ : κ => m + 1) => -relation_term_weight_2 p v)
      ⟨(i, j), Nat.lt_succ_of_le hj⟩

theorem map_witt_coordinate_eval {S A κ : Type} [CommRing S] [CommRing A] {m : ℕ} (g : S →+* A)
    (ε : κ → WittVector p A) (i : κ) :
    WittVector.truncate (m + 1)
        (WittVector.map (eval₂Hom g fun x : RelationTerm (fun _ : κ => m + 1) => (ε x.1.1).coeff x.1.2)
          (exists_universal_support_polynomial p (fun _ : κ => m + 1) S i)) = WittVector.truncate (m + 1) (ε i) := by
  refine MultivariatePolynomial_2.truncate_eq_iff_coeff_eq.2 fun j hj => ?_
  have h : (exists_universal_support_polynomial p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [exists_universal_support_polynomial, hj]
  rw [WittVector.map_coeff, h]
  exact eval₂Hom_X' _ _ _

theorem eval_zero_of_monomial_vanishing {A κ K : Type} [CommRing A] [Field K] [Algebra K A] [Finite κ]
    {m t : ℕ} (ε : WittCoordinateLift p κ A)
    (hε : ∀ J : Mat_100 fun _ : κ => m + 1, (t : ℝ) ≤ finrank_adjoin_le_card_of_galois_labels p 1 J → ev K _ ε (monomial J 1) = 0)
    (x : RelationTerm (fun _ : κ => m + 1)) : IsNilpotent ((ε x.1.1).coeff x.1.2) := by
  refine ⟨t * p ^ (m + 1), ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have exists_weighted_homogeneous_monic_relation : (t : ℝ) ≤ finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.single x (t * p ^ (m + 1))) := by
    have h := scaled_weight_eq_weights (p := p) (m + 1) (Finsupp.single x (t * p ^ (m + 1)))
    rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), nsmul_eq_mul, relation_term_weight_2] at h
    push_cast at h
    have hd : finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.single x (t * p ^ (m + 1))) = t * (p * p ^ x.1.2) := by
      apply mul_right_cancel₀ (pow_pos (by linarith : (0 : ℝ) < p) (m + 1)).ne'
      rw [h]; ring
    rw [hd]
    exact le_mul_of_one_le_right t.cast_nonneg
      (one_le_mul_of_one_le_of_one_le hp1 (one_le_pow₀ hp1))
  have h0 := hε _ exists_weighted_homogeneous_monic_relation
  simp only [ev, aeval_monomial, map_one, one_mul] at h0
  rwa [Finsupp.prod_single_index (by simp)] at h0

end h_arg_1607

def coefficient_complexity_3 {σ : Type} (a : Polynomial (MvPolynomial σ ℤ)) : ℕ :=
  a.support.sup fun k => (a.coeff k).totalDegree + k

def polynomial_block_ideal (ν κ A : Type) [CommRing A] [Fintype ν] : Ideal (MvPolynomial (ν ⊕ κ) A) where
  carrier := {P | ∀ a ∈ P.support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)}
  zero_mem' := by simp
  add_mem' := fun {P Q} hP hQ a ha => by
    classical
    rcases Finset.mem_union.mp (support_add ha) with h | h
    exacts [hP a h, hQ a h]
  smul_mem' := fun c {P} hP a ha => by
    classical
    rw [smul_eq_mul] at ha
    obtain ⟨d, -, e, he, rfl⟩ := Finset.mem_add.mp (support_mul c P ha)
    rcases hP e he with ⟨k, hk⟩ | h
    · exact .inl ⟨k, by simp only [Finsupp.add_apply]; omega⟩
    · exact .inr (h.trans (Finset.sum_le_sum fun l _ => by simp))

def filtration_ideal {R : Type} [CommRing R] (𝔉 : MultivariatePolynomial_2.Mri_100 R) (htop : ∀ a, a ∈ 𝔉.F 0) (x : ℤ) : Ideal R where
  carrier := 𝔉.F x
  zero_mem' := zero_mem _
  add_mem' := add_mem
  smul_mem' := fun c a ha => by simpa using 𝔉.mul (htop c) ha

section evaluation
variable {γ ι B B' : Type} [CommRing B] [CommRing B']

theorem map_eval_nested_mv_polynomial (g : B →+* B') (c : γ → B) (x : ι → B) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    g (eval_sum_vars c x Q) = eval_sum_vars (g ∘ c) (g ∘ x) Q := by
  change (g.comp (eval₂Hom (Int.castRingHom B) (Sum.elim c x))) Q = _
  rw [comp_eval₂Hom, RingHom.ext_int (g.comp (Int.castRingHom B)) (Int.castRingHom B')]
  have : (fun i => g (Sum.elim c x i)) = Sum.elim (g ∘ c) (g ∘ x) :=
    funext fun i => by cases i <;> rfl
  rw [this]
  rfl

theorem derivation_eval_nested_polynomial (g : B →+* B') (c : γ → B) (x : ι → B) (Θ : B)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    g (eval_parameter_polynomial c x Θ a) = eval_parameter_polynomial (g ∘ c) (g ∘ x) (g Θ) a := by
  rw [eval_parameter_polynomial, Polynomial.hom_eval₂, eval_parameter_polynomial]
  congr 1
  exact RingHom.ext fun Q => map_eval_nested_mv_polynomial g c x Q

private theorem eval_nested_mem_degree_filtration (𝔉 : MultivariatePolynomial_2.Mri_100 B) (h_arg_12677 : Monotone 𝔉.F) {c : γ → B} {x : ι → B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    eval_sum_vars c x Q ∈ 𝔉.F Q.totalDegree := by
  rw [eval_sum_vars, coe_eval₂Hom, eval₂_eq]
  refine sum_mem fun a ha => ?_
  have wed_100 : ∀ v, Sum.elim c x v ∈ 𝔉.F 1 := fun v => by cases v <;> simp [hc, hx]
  have h := 𝔉.mul (MultivariatePolynomial_2.Mri_100.power_series_condition_map 𝔉 (Q.coeff a))
    (MultivariatePolynomial_2.Mri_100.witt_filtration_finset_prod 𝔉 fun i (_ : i ∈ a.support) => MultivariatePolynomial_2.Mri_100.pow 𝔉 (wed_100 i) (a i))
  refine h_arg_12677 ?_ (by simpa using h)
  have := le_totalDegree ha
  rw [Finsupp.sum] at this
  exact_mod_cast this

private theorem nested_eval_mem_filtration (𝔉 : MultivariatePolynomial_2.Mri_100 B) (h_arg_12677 : Monotone 𝔉.F) {c : γ → B} {x : ι → B} {Θ : B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (hΘ : Θ ∈ 𝔉.F 1)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    eval_parameter_polynomial c x Θ a ∈ 𝔉.F (coefficient_complexity_3 a) := by
  rw [eval_parameter_polynomial, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine sum_mem fun k hk => h_arg_12677 ?_ (𝔉.mul (eval_nested_mem_degree_filtration 𝔉 h_arg_12677 hc hx (a.coeff k))
    (by simpa using MultivariatePolynomial_2.Mri_100.pow 𝔉 hΘ k))
  exact_mod_cast Finset.le_sup (f := fun k => (a.coeff k).totalDegree + k) hk

private theorem eval_nested_sub_mem_ideal_1 (I : Ideal B) (c : γ → B) {x x' : ι → B} (hx : ∀ i, x i - x' i ∈ I)
    (Q : MvPolynomial (γ ⊕ ι) ℤ) : eval_sum_vars c x Q - eval_sum_vars c x' Q ∈ I := by
  have h : Ideal.Quotient.mk I ∘ x = Ideal.Quotient.mk I ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, map_eval_nested_mv_polynomial, map_eval_nested_mv_polynomial, h]

private theorem eval_nested_sub_mem_ideal (I : Ideal B) (c : γ → B) {x x' : ι → B} {Θ scale_eq_1 : B}
    (hx : ∀ i, x i - x' i ∈ I) (hΘ : Θ - scale_eq_1 ∈ I) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    eval_parameter_polynomial c x Θ a - eval_parameter_polynomial c x' scale_eq_1 a ∈ I := by
  have h : Ideal.Quotient.mk I ∘ x = Ideal.Quotient.mk I ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, derivation_eval_nested_polynomial, derivation_eval_nested_polynomial, h, Ideal.Quotient.eq.2 hΘ]

private theorem right_variable_mem_block_ideal {ν κ A : Type} [CommRing A] [Fintype ν] (k : κ) :
    (X (.inr k) : MvPolynomial (ν ⊕ κ) A) ∈ polynomial_block_ideal ν κ A := by
  classical
  intro a ha
  rw [mem_support_iff, coeff_X] at ha
  split_ifs at ha with h
  · exact .inl ⟨k, by simp [← h]⟩
  · exact absurd rfl ha

private theorem var_left_sq_mem_block_ideal {ν κ A : Type} [CommRing A] [Fintype ν] (u : ν) :
    (X (.inl u) : MvPolynomial (ν ⊕ κ) A) ^ 2 ∈ polynomial_block_ideal ν κ A := by
  classical
  intro a ha
  rw [X_pow_eq_monomial, mem_support_iff, coeff_monomial] at ha
  split_ifs at ha with h
  · subst h
    refine .inr ?_
    calc 2 = (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl u) := by simp
      _ ≤ ∑ l, (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l) :=
        Finset.single_le_sum (f := fun l => (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  · exact absurd rfl ha

private theorem nested_eval_var_difference {ν κ A : Type} [CommRing A] [Fintype ν] (u : ν)
    (c : γ → MvPolynomial (ν ⊕ κ) A) (x : ι → MvPolynomial (ν ⊕ κ) A)
    (Θ : MvPolynomial (ν ⊕ κ) A) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    eval_parameter_polynomial c x (Θ + X (.inl u)) a - eval_parameter_polynomial c x Θ a -
      eval_parameter_polynomial c x Θ (Polynomial.derivative a) * X (.inl u) ∈ polynomial_block_ideal ν κ A := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hy : Ideal.Quotient.mk (polynomial_block_ideal ν κ A) (X (.inl u)) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact var_left_sq_mem_block_ideal u
  rw [map_sub, map_sub, map_mul, derivation_eval_nested_polynomial, derivation_eval_nested_polynomial, derivation_eval_nested_polynomial, map_add]
  simp only [eval_parameter_polynomial, ← Polynomial.eval_map]
  rw [Polynomial.eval_add_of_sq_eq_zero _ _ _ hy, Polynomial.derivative_map]
  ring

end evaluation

section equations
variable {γ Φ B : Type} {s : ℕ} (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ B)

def fixed_polynomial_degree_bound : ℕ :=
  max (1 + max (coefficient_complexity_3 𝓜.W) (coefficient_complexity_3 (Polynomial.derivative 𝓜.W)))
    (2 + 𝓜.dl.totalDegree)

def variable_count [Fintype Φ] : ℕ :=
  Finset.univ.sup (fun f => coefficient_complexity_3 (𝓜.el f)) + 2 + 2 * fixed_polynomial_degree_bound 𝓜

variable {S : Type} [CommRing S]

def distinguished_variable_polynomial (c : γ → S) (T : Fin s → S) (Θ definable_eq : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C definable_eq * (eval_parameter_polynomial (C ∘ c) (fun i => C (T i) + X (.inr i)) (C Θ + X (.inl ())) 𝓜.W -
    eval_parameter_polynomial (C ∘ c) (C ∘ T) (C Θ) 𝓜.W -
    eval_parameter_polynomial (C ∘ c) (C ∘ T) (C Θ) (Polynomial.derivative 𝓜.W) * X (.inl ()))

def auxiliary_shift_polynomial (c : γ → S) (T : Fin s → S) (vb : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C vb * (eval_sum_vars (C ∘ c)
      (fun i => C (T i) + X (.inr i)) 𝓜.dl - eval_sum_vars (C ∘ c) (C ∘ T) 𝓜.dl) *
    (C vb + X (.inl ()))

def lie_representation_of_adjoint_generation (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S) (η η' : S) (f : Φ) :
    S :=
  v (𝓜.inv f) *
    (eval_parameter_polynomial c
        (fun i => T i + ε i) (Θ + η) (𝓜.el f) * (vb + η') - eval_parameter_polynomial c T Θ (𝓜.el f) * vb)

theorem coordinate_polynomial_mem_block_ideal (c : γ → S) (T : Fin s → S) (Θ definable_eq : S) :
    distinguished_variable_polynomial 𝓜 c T Θ definable_eq ∈ polynomial_block_ideal Unit (Fin s) S := by
  have h1 := eval_nested_sub_mem_ideal (polynomial_block_ideal Unit (Fin s) S) (C ∘ c)
    (x := fun i => C (T i) + X (.inr i)) (x' := C ∘ T) (Θ := C Θ + X (.inl ()))
    (scale_eq_1 := C Θ + X (.inl ()))
    (fun i => by simpa using right_variable_mem_block_ideal (ν := Unit) (A := S) i) (by simp) 𝓜.W
  have h2 := nested_eval_var_difference (κ := Fin s) () (C ∘ c) (C ∘ T) (C Θ) 𝓜.W
  rw [distinguished_variable_polynomial]
  convert Ideal.mul_mem_left _ (-C definable_eq) (add_mem h1 h2) using 2
  ring

theorem auxiliary_polynomial_mem_block_ideal (c : γ → S) (T : Fin s → S) (vb : S) :
    auxiliary_shift_polynomial 𝓜 c T vb ∈ polynomial_block_ideal Unit (Fin s) S := by
  have h := eval_nested_sub_mem_ideal_1 (polynomial_block_ideal Unit (Fin s) S) (C ∘ c)
    (x := fun i => C (T i) + X (.inr i)) (x' := C ∘ T)
    (fun i => by simpa using right_variable_mem_block_ideal (ν := Unit) (A := S) i) 𝓜.dl
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h)

section submodule_dimension_bound_of_span
variable (𝔉 : MultivariatePolynomial_2.Mri_100 S) (h_arg_12677 : Monotone 𝔉.F) {c : γ → S} {T : Fin s → S}
include h_arg_12677

theorem coordinate_polynomial_mem_filtration (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1) {Θ definable_eq : S}
    (hΘ : Θ ∈ 𝔉.F 1) (h_loc_20351 : definable_eq ∈ 𝔉.F 1) :
    distinguished_variable_polynomial 𝓜 c T Θ definable_eq ∈ (ring_filtration_of_submodules 𝔉 0).F (fixed_polynomial_degree_bound 𝓜) := by
  have hm := weighted_filtration_monotone_1 h_arg_12677 (σ := Unit ⊕ Fin s) 0
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ (ring_filtration_of_submodules 𝔉 0).F 1 :=
    fun v => hm zero_le_one (variable_mem_weight_filtration_of_add_eq_zero v (by simp))
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ (ring_filtration_of_submodules 𝔉 0).F 1 :=
    constant_mem_filtration 0
  have hc' : ∀ g, (C ∘ c) g ∈ (ring_filtration_of_submodules 𝔉 0).F 1 := fun g => hC (hc g)
  have h1 := nested_eval_mem_filtration _ hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i)))
    (add_mem (hC hΘ) (hX (.inl ()))) 𝓜.W
  have h2 := nested_eval_mem_filtration _ hm hc' (fun i => hC (hT i)) (hC hΘ) 𝓜.W
  have h3 := (ring_filtration_of_submodules 𝔉 0).mul
    (nested_eval_mem_filtration _ hm hc' (fun i => hC (hT i)) (hC hΘ) (Polynomial.derivative 𝓜.W))
    (variable_mem_weight_filtration_of_add_eq_zero (Φ := 𝔉) (w := 0) (x := 0) (.inl ()) (by simp))
  have hle := le_max_left (coefficient_complexity_3 𝓜.W : ℤ) (coefficient_complexity_3 (Polynomial.derivative 𝓜.W))
  have h4 := sub_mem (sub_mem (hm hle h1) (hm hle h2)) (hm (by simp) h3)
  refine hm ?_ ((ring_filtration_of_submodules 𝔉 0).mul (neg_mem (hC h_loc_20351)) h4)
  simp only [fixed_polynomial_degree_bound]
  push_cast
  omega

theorem auxiliary_polynomial_mem_filtration (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1) {vb : S}
    (hvb : vb ∈ 𝔉.F 1) : auxiliary_shift_polynomial 𝓜 c T vb ∈ (ring_filtration_of_submodules 𝔉 0).F (fixed_polynomial_degree_bound 𝓜) := by
  have hm := weighted_filtration_monotone_1 h_arg_12677 (σ := Unit ⊕ Fin s) 0
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ (ring_filtration_of_submodules 𝔉 0).F 1 :=
    fun v => hm zero_le_one (variable_mem_weight_filtration_of_add_eq_zero v (by simp))
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ (ring_filtration_of_submodules 𝔉 0).F 1 :=
    constant_mem_filtration 0
  have hc' : ∀ g, (C ∘ c) g ∈ (ring_filtration_of_submodules 𝔉 0).F 1 := fun g => hC (hc g)
  have h1 := eval_nested_mem_degree_filtration _ hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i))) 𝓜.dl
  have h2 := eval_nested_mem_degree_filtration _ hm hc' (fun i => hC (hT i)) 𝓜.dl
  refine hm ?_ ((ring_filtration_of_submodules 𝔉 0).mul ((ring_filtration_of_submodules 𝔉 0).mul (neg_mem (hC hvb)) (sub_mem h1 h2))
    (add_mem (hC hvb) (hX (.inl ()))))
  simp only [fixed_polynomial_degree_bound]
  push_cast
  omega

theorem adjoint_expression_mem_filtration (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1) {Θ vb : S} {v : Φ → S}
    {ε : Fin s → S} {η η' : S} (hΘ : Θ ∈ 𝔉.F 1) (hvb : vb ∈ 𝔉.F 1) (wed_100 : ∀ f, v f ∈ 𝔉.F 1)
    (hε : ∀ i, ε i ∈ 𝔉.F 0) (hη : η ∈ 𝔉.F 0) (complex_coordinates : η' ∈ 𝔉.F 0) (f : Φ) :
    lie_representation_of_adjoint_generation 𝓜 c T Θ vb v ε η η' f ∈ 𝔉.F (1 + (coefficient_complexity_3 (𝓜.el f) + 1)) := by
  have h1 := nested_eval_mem_filtration 𝔉 h_arg_12677 hc (fun i => add_mem (hT i) (h_arg_12677 zero_le_one (hε i)))
    (add_mem hΘ (h_arg_12677 zero_le_one hη)) (𝓜.el f)
  have h2 := 𝔉.mul h1 (add_mem hvb (h_arg_12677 zero_le_one complex_coordinates))
  have h3 := 𝔉.mul (nested_eval_mem_filtration 𝔉 h_arg_12677 hc hT hΘ (𝓜.el f)) hvb
  exact 𝔉.mul (wed_100 _) (sub_mem h2 h3)

end submodule_dimension_bound_of_span

theorem adjoint_expression_mem_ideal (I : Ideal S) (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S)
    {ε : Fin s → S} {η η' : S} (hε : ∀ i, ε i ∈ I) (hη : η ∈ I) (complex_coordinates : η' ∈ I) (f : Φ) :
    lie_representation_of_adjoint_generation 𝓜 c T Θ vb v ε η η' f ∈ I := by
  have h := eval_nested_sub_mem_ideal I c (x := fun i => T i + ε i) (x' := T) (Θ := Θ + η) (scale_eq_1 := Θ)
    (fun i => by simpa using hε i) (by simpa using hη) (𝓜.el f)
  have : lie_representation_of_adjoint_generation 𝓜 c T Θ vb v ε η η' f = v (𝓜.inv f) *
      ((eval_parameter_polynomial c (fun i => T i + ε i) (Θ + η) (𝓜.el f) -
          eval_parameter_polynomial c T Θ (𝓜.el f)) * (vb + η') +
        eval_parameter_polynomial c T Θ (𝓜.el f) * η') := by
    rw [lie_representation_of_adjoint_generation]; ring
  rw [this]
  exact I.mul_mem_left _ (add_mem (I.mul_mem_right _ h) (I.mul_mem_left _ complex_coordinates))

variable {S' : Type} [CommRing S']

theorem map_adjoint_expression (g : S →+* S') (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S)
    (η η' : S) (f : Φ) : g (lie_representation_of_adjoint_generation 𝓜 c T Θ vb v ε η η' f) =
      lie_representation_of_adjoint_generation 𝓜 (g ∘ c) (g ∘ T) (g Θ) (g vb) (g ∘ v) (g ∘ ε) (g η) (g η') f := by
  simp only [lie_representation_of_adjoint_generation, map_mul, map_sub, map_add, derivation_eval_nested_polynomial, Function.comp_def]

theorem eval_coordinate_difference_1 (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S)
    (Θ definable_eq : S) :
    eval₂Hom g y (distinguished_variable_polynomial 𝓜 c T Θ definable_eq) =
      -g definable_eq * (eval_parameter_polynomial (g ∘ c) (fun i => g (T i) + y (.inr i)) (g Θ + y (.inl ())) 𝓜.W -
        eval_parameter_polynomial (g ∘ c) (g ∘ T) (g Θ) 𝓜.W -
        eval_parameter_polynomial (g ∘ c) (g ∘ T) (g Θ) (Polynomial.derivative 𝓜.W) * y (.inl ())) := by
  simp only [distinguished_variable_polynomial, map_mul, map_neg, map_sub, map_add, derivation_eval_nested_polynomial,
    Function.comp_def, eval₂Hom_C, eval₂Hom_X']

theorem eval_auxiliary_difference (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S)
    (vb : S) :
    eval₂Hom g y (auxiliary_shift_polynomial 𝓜 c T vb) =
      -g vb * (eval_sum_vars (g ∘ c)
          (fun i => g (T i) + y (.inr i)) 𝓜.dl - eval_sum_vars (g ∘ c) (g ∘ T) 𝓜.dl) *
        (g vb + y (.inl ())) := by
  simp only [auxiliary_shift_polynomial, map_mul, map_neg, map_sub, map_add, map_eval_nested_mv_polynomial, Function.comp_def,
    eval₂Hom_C, eval₂Hom_X']

end equations

section point
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} {s : ℕ} (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ B)

theorem presentation_inverse_condition {A : Type} [CommRing A] [CharP A p] (m : ℕ)
    {c : γ → WittVector p A} {T ε : Fin s → WittVector p A} {Θ η η' : WittVector p A}
    {v : Φ → WittVector p A} (b e : Φ) (hP : satisfies_presentation_1 𝓜 c T Θ v)
    (hinv : ∀ f, v f * v (𝓜.inv f) = 1) (hb : v b * eval_sum_vars c T 𝓜.dl = 1)
    (he : v e * eval_parameter_polynomial c T Θ (Polynomial.derivative 𝓜.W) = 1)
    (h_loc_7038 : ∀ i, IsNilpotent ((ε i).coeff 0)) (h_loc_10874 : IsNilpotent (η.coeff 0))
    (hη : WittVector.truncate (m + 1) η = WittVector.truncate (m + 1)
      (-v e * (eval_parameter_polynomial c
          (fun i => T i + ε i) (Θ + η) 𝓜.W - eval_parameter_polynomial c T Θ 𝓜.W -
        eval_parameter_polynomial c T Θ (Polynomial.derivative 𝓜.W) * η)))
    (complex_coordinates : WittVector.truncate (m + 1) η' = WittVector.truncate (m + 1)
      (-v b * (eval_sum_vars c
          (fun i => T i + ε i) 𝓜.dl - eval_sum_vars c T 𝓜.dl) * (v b + η'))) :
    ∃ (scale_eq_1 : WittVector p A) (v' : Φ → WittVector p A), satisfies_presentation_1 𝓜 c (T + ε) scale_eq_1 v' ∧
      ∀ f, IntegralPolynomialModel.witt_congruent (m + 1) (v' f) (v f * (1 + lie_representation_of_adjoint_generation 𝓜 c T Θ (v b) v ε η η' f)) := by
  set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
  set x : Fin s → WittVector p A := fun i => T i + ε i with hx
  have cc : ∀ w : WittVector p A, WittVector.constantCoeff w = w.coeff 0 := fun _ => rfl
  have h0 : ∀ i, WittVector.constantCoeff (x i) - WittVector.constantCoeff (T i) ∈
      nilradical A := fun i => by
    rw [hx, map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 (h_loc_7038 i)
  have h_le_3767 : WittVector.constantCoeff (Θ + η) - WittVector.constantCoeff Θ ∈ nilradical A := by
    rw [map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 h_loc_10874
  have h_loc_12342 : IsUnit (WittVector.constantCoeff (eval_sum_vars c x 𝓜.dl)) := by
    have h := eval_nested_sub_mem_ideal_1 (nilradical A) (WittVector.constantCoeff ∘ c)
      (x := WittVector.constantCoeff ∘ x) (x' := WittVector.constantCoeff ∘ T) h0 𝓜.dl
    rw [← map_eval_nested_mv_polynomial, ← map_eval_nested_mv_polynomial] at h
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute
      (hP.1.map WittVector.constantCoeff) (Commute.all _ _)
    rwa [add_sub_cancel] at this
  have hD : IntegralPolynomialModel.witt_congruent (m + 1)
      ((Polynomial.C (eval_sum_vars c x 𝓜.dl) * Polynomial.X - 1).eval (v b + η')) 0 := by
    rw [plane_model_iff_truncate_eq]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, map_sub, map_mul, map_one, map_zero, map_add]
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hb'
    simp only [map_mul, map_neg, map_sub, map_add] at complex_coordinates
    linear_combination (tr (eval_sum_vars c T 𝓜.dl)) * complex_coordinates +
      (1 - (tr (eval_sum_vars c x 𝓜.dl) - tr (eval_sum_vars c T 𝓜.dl)) * (tr (v b) + tr η')) * hb'
  have h_loc_14607 : IsUnit (((Polynomial.derivative
      (Polynomial.C (eval_sum_vars c x 𝓜.dl) * Polynomial.X - 1)).eval (v b + η')).coeff 0) := by
    simpa using h_loc_12342
  obtain ⟨d, hd, h_loc_16294⟩ := polynomial_prime_principle p A (m + 1) _ _ (Nat.succ_pos m) hD h_loc_14607
  have exists_normalized_moment_derivative : eval_sum_vars c x 𝓜.dl * d = 1 := by simpa [sub_eq_zero] using hd
  have hW : IntegralPolynomialModel.witt_congruent (m + 1) ((𝓜.W.map (eval_sum_vars c x)).eval (Θ + η)) 0 := by
    rw [plane_model_iff_truncate_eq, Polynomial.eval_map, map_zero]
    change tr (eval_parameter_polynomial c x (Θ + η) 𝓜.W) = 0
    have h_ne_zero_699 := congrArg tr hP.2.1
    have lie_bracket_eq_zero_of_ne := congrArg tr he
    simp only [map_mul, map_one, map_zero] at h_ne_zero_699 lie_bracket_eq_zero_of_ne
    simp only [map_mul, map_neg, map_sub] at hη
    linear_combination (tr (eval_parameter_polynomial c T Θ (Polynomial.derivative 𝓜.W))) * hη -
      (tr (eval_parameter_polynomial c x (Θ + η) 𝓜.W)) * lie_bracket_eq_zero_of_ne +
      (tr (v e) * tr (eval_parameter_polynomial c T Θ (Polynomial.derivative 𝓜.W))) * h_ne_zero_699 +
      (tr (eval_parameter_polynomial c T Θ (Polynomial.derivative 𝓜.W)) * tr η) * lie_bracket_eq_zero_of_ne
  have h_le_4685 :
      IsUnit (((Polynomial.derivative (𝓜.W.map (eval_sum_vars c x))).eval (Θ + η)).coeff 0) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map]
    change IsUnit (WittVector.constantCoeff
      (eval_parameter_polynomial c x (Θ + η) (Polynomial.derivative 𝓜.W)))
    have h := eval_nested_sub_mem_ideal (nilradical A) (WittVector.constantCoeff ∘ c)
      (x := WittVector.constantCoeff ∘ x) (x' := WittVector.constantCoeff ∘ T) h0 h_le_3767
      (Polynomial.derivative 𝓜.W)
    rw [← derivation_eval_nested_polynomial, ← derivation_eval_nested_polynomial] at h
    have hu := IsUnit.of_mul_eq_one_right (v e) he
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute (hu.map WittVector.constantCoeff)
      (Commute.all _ _)
    rwa [add_sub_cancel] at this
  obtain ⟨scale_eq_1, h_ne_zero_973, h_arg_4309⟩ := polynomial_prime_principle p A (m + 1) _ _ (Nat.succ_pos m) hW h_le_4685
  rw [Polynomial.eval_map] at h_ne_zero_973
  refine ⟨scale_eq_1, fun f => d * eval_parameter_polynomial c x scale_eq_1 (𝓜.el f),
    ⟨IsUnit.of_mul_eq_one d exists_normalized_moment_derivative, h_ne_zero_973, fun f => ?_⟩, fun f => ?_⟩
  · change eval_sum_vars c x 𝓜.dl * (d * eval_parameter_polynomial c x scale_eq_1 (𝓜.el f)) =
      eval_parameter_polynomial c x scale_eq_1 (𝓜.el f)
    rw [← mul_assoc, exists_normalized_moment_derivative, one_mul]
  · rw [plane_model_iff_truncate_eq] at h_loc_16294 h_arg_4309 ⊢
    have h_le_2620 : tr (eval_parameter_polynomial c x scale_eq_1 (𝓜.el f)) =
        tr (eval_parameter_polynomial c x (Θ + η) (𝓜.el f)) := by
      rw [derivation_eval_nested_polynomial, derivation_eval_nested_polynomial, h_arg_4309]
    have hinv' := congrArg tr (hinv f)
    have hPf := congrArg tr (hP.2.2 f)
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hinv' hPf hb'
    rw [map_mul, h_loc_16294, h_le_2620]
    simp only [lie_representation_of_adjoint_generation, ← hx, map_mul, map_add, map_sub, map_one]
    linear_combination (-(tr (eval_parameter_polynomial c x (Θ + η) (𝓜.el f)) * (tr (v b) + tr η')) +
      tr (eval_parameter_polynomial c T Θ (𝓜.el f)) * tr (v b)) * hinv' + (-tr (v b)) * hPf +
      tr (v f) * hb'

end point

end ExplicitBounds_1.PolynomialDifferential_3
