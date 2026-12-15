module
public import P.PairCostLeOfMinimal_M14627
public import Q.ArithmeticAction_M54411

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.MultivariateCoefficients
open MvPolynomial MultivariatePolynomial_2

section Weight

variable {σ R : Type} [CommRing R] (w : σ → ℕ)

def weight_subgroup (x : ℤ) : AddSubgroup (MvPolynomial σ R) where
  carrier := {P | ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x}
  add_mem' := by
    classical
    intro P Q hP hQ b hb
    rcases Finset.mem_union.mp (support_add hb) with h | h
    exacts [hP b h, hQ b h]
  zero_mem' := by
    intro b hb
    simp at hb
  neg_mem' := by
    intro P hP b hb
    exact hP b (by rwa [support_neg] at hb)

theorem mem_weight_subgroup_iff_1 {x : ℤ} {P : MvPolynomial σ R} :
    P ∈ weight_subgroup w x ↔ ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x := Iff.rfl

theorem constant_mem_weight_subgroup (a : R) : C a ∈ weight_subgroup (σ := σ) w 0 := (mem_weight_subgroup_iff_1 w).2 fun b hb => by
  rw [C_apply] at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp

theorem variable_mem_weight_piece (v : σ) : (X v : MvPolynomial σ R) ∈ weight_subgroup w (w v) :=
  (mem_weight_subgroup_iff_1 w).2 fun b hb => by
    change b ∈ (monomial (Finsupp.single v 1) (1 : R)).support at hb
    rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
    simp [Finsupp.weight_apply, Finsupp.sum_single_index]

def weighted_polynomial_filtration_3 : Mri_100 (MvPolynomial σ R) where
  F := weight_subgroup w
  one := C_1 (R := R) ▸ constant_mem_weight_subgroup w 1
  mul := by
    classical
    intro x y P Q hP hQ b hb
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp (support_mul P Q hb)
    rw [map_add, Nat.cast_add]
    exact add_le_add (hP c hc) (hQ d hd)

theorem polynomial_filtration_monotone_1 : Monotone (weighted_polynomial_filtration_3 (R := R) w).F := fun _ _ hxy _ hP =>
  (mem_weight_subgroup_iff_1 w).2 fun b hb => ((mem_weight_subgroup_iff_1 w).1 hP b hb).trans hxy

theorem mem_weight_subgroup_iff {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ weight_subgroup w (N : ℤ) ↔ weighted_polynomial_relation_1 w N P := by
  simp only [mem_weight_subgroup_iff_1, weighted_polynomial_relation_1, Nat.cast_le]

theorem pow_mem_complexity {S : Type} [CommRing S] (Φ : Mri_100 S) {a : S} {x : ℤ} (h : a ∈ Φ.F x) (k : ℕ) :
    a ^ k ∈ Φ.F (k * x) := by
  induction k with
  | zero => simpa using Φ.one
  | succ k ih =>
    rw [pow_succ]
    convert Φ.mul ih h using 2
    push_cast
    ring

theorem monomial_substitution_mem_weight {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ weight_subgroup w' (w v)) (b : σ →₀ ℕ) :
    (b.prod fun v k => φ v ^ k) ∈ weight_subgroup w' (Finsupp.weight w b) := by
  classical
  have key : ∀ t : Finset σ, (∏ v ∈ t, φ v ^ b v) ∈ weight_subgroup w' ((∑ v ∈ t, b v * w v : ℕ) : ℤ) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, Nat.cast_zero]
      exact (weighted_polynomial_filtration_3 w').one
    | insert v t wed_100 ih =>
      rw [Finset.prod_insert wed_100, Finset.sum_insert wed_100, Nat.cast_add]
      have h1 := pow_mem_complexity (weighted_polynomial_filtration_3 w') (hφ v) (b v)
      rw [← Nat.cast_mul] at h1
      exact (weighted_polynomial_filtration_3 w').mul h1 ih
  have hw : Finsupp.weight w b = ∑ v ∈ b.support, b v * w v := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [hw]
  exact key b.support

theorem aeval_mem_weight_subgroup {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ weight_subgroup w' (w v)) {x : ℤ} {Q : MvPolynomial σ R} (hQ : Q ∈ weight_subgroup w x) :
    aeval φ Q ∈ weight_subgroup w' x := by
  classical
  rw [Q.as_sum, map_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  rw [aeval_monomial, algebraMap_eq]
  have h := (weighted_polynomial_filtration_3 w').mul (constant_mem_weight_subgroup w' (Q.coeff b)) (monomial_substitution_mem_weight w w' φ hφ b)
  rw [zero_add] at h
  exact polynomial_filtration_monotone_1 w' ((mem_weight_subgroup_iff_1 w).1 hQ b hb) h

end Weight

variable (p : ℕ) [Fact p.Prime]

theorem map_witt_head_tail {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {m : ℕ} (x₀ : A) (y : Fin m → A) :
    WittVector.map g (exi_110 p x₀ y) = exi_110 p (g x₀) (fun j => g (y j)) := by
  ext j
  rw [WittVector.map_coeff]
  rcases j with _ | j
  · simp [exi_110]
  · simp only [exi_110, WittVector.coeff_mk]
    split_ifs <;> simp

def witt_vector_of_row_pair {A : Type} [CommRing A] {s m : ℕ} (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector p A :=
  exi_110 p 1 (fun j => y (i₀, j)) ^ n * (if i = i₀ then 1 else exi_110 p 1 fun j => y (i, j))

theorem map_witt_vector_of_row_pair {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector.map g (witt_vector_of_row_pair p y n i₀ i) = witt_vector_of_row_pair p (fun v => g (y v)) n i₀ i := by
  unfold witt_vector_of_row_pair
  split_ifs <;> simp [map_witt_head_tail]

def universal_polynomial_coordinate (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) (v : Fin s × Fin m) :
    GradedVanishingFiltration R s m :=
  (witt_vector_of_row_pair p (X : Fin s × Fin m → GradedVanishingFiltration R s m) (e v.1 % (p : ℤ) ^ m).toNat i₀ v.1).coeff (v.2 + 1)

theorem variable_substitution_eq_aeval (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) :
    graded_coordinate_endomorphism p R m e i₀ = aeval (universal_polynomial_coordinate p R m e i₀) :=
  rfl

theorem witt_complexity_variable {R : Type} [CommRing R] {s m : ℕ} (i : Fin s) :
    wit_102 (weighted_polynomial_filtration_3 (R := R) (siegel_family_bound p (s := s) (m := m))) 0 m (exi_110 p (A := GradedVanishingFiltration R s m) 1 fun j => X (i, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [exi_110] using (weighted_polynomial_filtration_3 (R := R) (siegel_family_bound p (s := s) (m := m))).one
  · simp only [exi_110, WittVector.coeff_mk]
    split_ifs with h
    · refine polynomial_filtration_monotone_1 _ (le_of_eq ?_) (variable_mem_weight_piece (R := R) (siegel_family_bound p (s := s) (m := m)) (i, ⟨j, h⟩))
      simp only [siegel_family_bound]
      push_cast
      ring
    · exact zero_mem _

theorem mem_weighted_polynomial_submodule_1 {R : Type} [CommRing R] {s m : ℕ} [CharP (GradedVanishingFiltration R s m) p] (n : ℕ) (i₀ : Fin s)
    (v : Fin s × Fin m) :
    (witt_vector_of_row_pair p (X : Fin s × Fin m → GradedVanishingFiltration R s m) n i₀ v.1).coeff (v.2 + 1) ∈
      weight_subgroup (siegel_family_bound p) (siegel_family_bound p v : ℤ) := by
  have hm := polynomial_filtration_monotone_1 (R := R) (siegel_family_bound p (s := s) (m := m))
  have h1 : wit_102 (weighted_polynomial_filtration_3 (R := R) (siegel_family_bound p (s := s) (m := m))) 0 m
      (if v.1 = i₀ then 1 else exi_110 p (A := GradedVanishingFiltration R s m) 1 fun j => X (v.1, j)) := by
    split_ifs
    · exact witt_coefficient_condition.toR hm witt_coefficient_condition.tendsto_of_flat_valuation_transfer
    · exact witt_complexity_variable p v.1
  have h : wit_102 (weighted_polynomial_filtration_3 (R := R) (siegel_family_bound p (s := s) (m := m))) 0 m
      (witt_vector_of_row_pair p (X : Fin s × Fin m → GradedVanishingFiltration R s m) n i₀ v.1) := by
    unfold witt_vector_of_row_pair
    simpa only [add_zero] using wit_102.mul hm (wit_102.pow hm (witt_complexity_variable p i₀) n) h1
  have wed_100 := v.2.isLt
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [siegel_family_bound]
  push_cast
  ring

variable (K : Type) [Field K] [CharP K p]

theorem graded_map_weighted_relation {s m : ℕ} {R : Type} [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : GradedVanishingFiltration R s m) (N : ℕ) (hQ : weighted_polynomial_relation_1 (siegel_family_bound p) N Q) : weighted_polynomial_relation_1 (siegel_family_bound p) N (graded_coordinate_endomorphism p R m e i₀ Q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · haveI : CharP (GradedVanishingFiltration R s m) p :=
      charP_of_injective_algebraMap (algebraMap K (GradedVanishingFiltration R s m)).injective p
    rw [← mem_weight_subgroup_iff] at hQ ⊢
    rw [variable_substitution_eq_aeval]
    exact aeval_mem_weight_subgroup _ _ _ (fun v => mem_weighted_polynomial_submodule_1 p _ i₀ v) hQ

theorem graded_map_coeff_mem {s m : ℕ} {R : Type} [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : GradedVanishingFiltration R s m) (V : Submodule K R) (hQ : ∀ b, Q.coeff b ∈ V) (b : Fin s × Fin m →₀ ℕ) :
    (graded_coordinate_endomorphism p R m e i₀ Q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      universal_polynomial_coordinate p R m e i₀ v ∈ (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range := fun v =>
    RingHom.mem_range.2 ⟨universal_polynomial_coordinate p K m e i₀ v, by
      unfold universal_polynomial_coordinate
      rw [← WittVector.map_coeff, map_witt_vector_of_row_pair]
      simp [map_X]⟩
  rw [variable_substitution_eq_aeval, Q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq, coeff_C_mul]
  have height_bound_prod : (c.prod fun v k => universal_polynomial_coordinate p R m e i₀ v ^ k) ∈
      (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range :=
    (prod_mem fun v _ => pow_mem (hφ v) _ : (∏ v ∈ c.support, universal_polynomial_coordinate p R m e i₀ v ^ c v) ∈ _)
  obtain ⟨P, hP⟩ := RingHom.mem_range.1 height_bound_prod
  rw [← hP, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ (hQ c)

theorem eval_graded_map {s m : ℕ} {R : Type} [CommRing R] (e : Fin s → ℤ) (i₀ : Fin s) (Q : GradedVanishingFiltration R s m)
    {A : Type} [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A) :
    eval₂ f v' (graded_coordinate_endomorphism p R m e i₀ Q) =
      eval₂ f (fun v => (witt_vector_of_row_pair p v' (e v.1 % (p : ℤ) ^ m).toNat i₀ v.1).coeff (v.2 + 1)) Q := by
  have hk : (eval₂Hom f v').comp (algebraMap R (GradedVanishingFiltration R s m)) = f := RingHom.ext fun r => by simp
  show eval₂Hom f v' (graded_coordinate_endomorphism p R m e i₀ Q) = _
  rw [variable_substitution_eq_aeval, aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, universal_polynomial_coordinate]
  rw [← WittVector.map_coeff, map_witt_vector_of_row_pair]
  simp

end w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.MultivariateCoefficients

open w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.MultivariateCoefficients in
theorem w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.variable_substitution : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.prime_characteristic_field_condition p K := by
  intro p _ K _ _ s m R _ _ e i₀ Q
  exact ⟨fun N hN => graded_map_weighted_relation p K e i₀ Q N hN, fun V hV b => graded_map_coeff_mem p K e i₀ Q V hV b,
    fun A _ f v' => eval_graded_map p e i₀ Q f v'⟩
