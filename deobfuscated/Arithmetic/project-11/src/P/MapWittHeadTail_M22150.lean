import P.PowMemComplexity_M08066
import Q.ArithmeticAction_M54411
import P.WittCoordinatePoint_M59699

noncomputable section

namespace ExplicitBounds_1.multivariate_polynomial_hypothesis_3

open MvPolynomial MultivariatePolynomial_2

theorem map_witt_head_tail (p : ℕ) [Fact p.Prime] {A B : Type} [CommRing A] [CommRing B] (g : A →+* B)
    {m : ℕ} (x₀ : A) (y : Fin m → A) :
    WittVector.map g (IntegralPolynomialModel.witt_of_head_tail p x₀ y) = IntegralPolynomialModel.witt_of_head_tail p (g x₀)
        (fun j => g (y j)) := by
  ext (_ | j)
  · simp [IntegralPolynomialModel.witt_of_head_tail]
  · simp only [WittVector.map_coeff, IntegralPolynomialModel.witt_of_head_tail, WittVector.coeff_mk]
    split_ifs <;> simp

variable (p : ℕ) [Fact p.Prime]

private def witt_vector_of_row_pair {A : Type} [CommRing A] {s m : ℕ} (y : Fin s × Fin m → A) (n : ℕ)
    (i₀ i : Fin s) : WittVector p A :=
  IntegralPolynomialModel.witt_of_head_tail p 1 (fun j => y (i₀, j)) ^ n *
    (if i = i₀ then 1 else IntegralPolynomialModel.witt_of_head_tail p 1 fun j => y (i, j))

private theorem map_witt_vector_of_row_pair {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector.map g (witt_vector_of_row_pair p y n i₀ i) = witt_vector_of_row_pair p (fun v => g (y v)) n i₀ i := by
  unfold witt_vector_of_row_pair
  split_ifs <;> simp [map_witt_head_tail]

private def universal_polynomial_coordinate (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s)
    (v : Fin s × Fin m) : IntegralPolynomialModel.polynomial_coordinate_ring R s m :=
  (witt_vector_of_row_pair p (X : Fin s × Fin m → IntegralPolynomialModel.polynomial_coordinate_ring R s m) (e v.1 % (p : ℤ) ^ m).toNat
      i₀ v.1).coeff (v.2 + 1)

private theorem variable_substitution_eq_aeval (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ)
    (i₀ : Fin s) :
    IntegralPolynomialModel.variable_substitution p R m e i₀ = aeval (universal_polynomial_coordinate p R m e i₀) :=
  rfl

omit [Fact p.Prime] in
private theorem witt_complexity_variable {R : Type} [CommRing R] {s m : ℕ} (i : Fin s) :
    wit_102 (polynomial_complexity_filtration (R := R) (IntegralPolynomialModel.prime_local_pole_data p (s := s) (m := m))) 0 m
      (IntegralPolynomialModel.witt_of_head_tail p (A := IntegralPolynomialModel.polynomial_coordinate_ring R s m) 1
        fun j => X (i, j)) := by
  rintro (_ | j) _
  · simpa [IntegralPolynomialModel.witt_of_head_tail] using
      (polynomial_complexity_filtration (R := R) (IntegralPolynomialModel.prime_local_pole_data p (s := s) (m := m))).one
  · simp only [IntegralPolynomialModel.witt_of_head_tail, WittVector.coeff_mk]
    split_ifs with h
    · refine monotone_polynomial_complexity_filtration _ (le_of_eq ?_)
        (variable_mem_weighted_submodule (R := R) (IntegralPolynomialModel.prime_local_pole_data p (s := s) (m := m)) (i, ⟨j, h⟩))
      simp only [IntegralPolynomialModel.prime_local_pole_data]
      push_cast
      ring
    · exact zero_mem _

private theorem mem_weighted_polynomial_submodule_1 {R : Type} [CommRing R] {s m : ℕ}
    [CharP (IntegralPolynomialModel.polynomial_coordinate_ring R s m) p] (n : ℕ) (i₀ : Fin s) (v : Fin s × Fin m) :
    (witt_vector_of_row_pair p (X : Fin s × Fin m → IntegralPolynomialModel.polynomial_coordinate_ring R s m) n i₀ v.1).coeff (v.2 + 1) ∈
      weighted_polynomial_atlas_submodule (IntegralPolynomialModel.prime_local_pole_data p) (IntegralPolynomialModel.prime_local_pole_data p v : ℤ) := by
  have hm := monotone_polynomial_complexity_filtration (R := R) (IntegralPolynomialModel.prime_local_pole_data p (s := s) (m := m))
  have h1 : wit_102 (polynomial_complexity_filtration (R := R) (IntegralPolynomialModel.prime_local_pole_data p (s := s) (m := m))) 0 m
      (if v.1 = i₀ then 1 else IntegralPolynomialModel.witt_of_head_tail p (A := IntegralPolynomialModel.polynomial_coordinate_ring R s m) 1
          fun j => X (v.1, j)) := by
    split_ifs
    · exact witt_coefficient_condition.toR hm witt_coefficient_condition.tendsto_of_flat_valuation_transfer
    · exact witt_complexity_variable p v.1
  have h : wit_102 (polynomial_complexity_filtration (R := R) (IntegralPolynomialModel.prime_local_pole_data p (s := s) (m := m))) 0 m
      (witt_vector_of_row_pair p (X : Fin s × Fin m → IntegralPolynomialModel.polynomial_coordinate_ring R s m) n i₀ v.1) := by
    rw [witt_vector_of_row_pair]
    simpa only [add_zero] using wit_102.mul hm (wit_102.pow hm (witt_complexity_variable p i₀) n) h1
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [IntegralPolynomialModel.prime_local_pole_data]
  push_cast
  ring

theorem weighted_relation_of_local_pole_data (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (s m : ℕ) (R : Type) [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : IntegralPolynomialModel.polynomial_coordinate_ring R s m) :
    (∀ N, weighted_polynomial_relation_1 (IntegralPolynomialModel.prime_local_pole_data p) N Q →
        weighted_polynomial_relation_1 (IntegralPolynomialModel.prime_local_pole_data p) N (IntegralPolynomialModel.variable_substitution p R m e i₀ Q)) ∧
      (∀ V : Submodule K R, (∀ b, Q.coeff b ∈ V) →
        ∀ b, (IntegralPolynomialModel.variable_substitution p R m e i₀ Q).coeff b ∈ V) ∧
      ∀ (A : Type) [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A),
        eval₂ f v' (IntegralPolynomialModel.variable_substitution p R m e i₀ Q) =
          eval₂ f (fun v => ((IntegralPolynomialModel.witt_of_head_tail p 1 (fun j => v' (i₀, j)) ^
              (e v.1 % (p : ℤ) ^ m).toNat *
            (if v.1 = i₀ then 1 else IntegralPolynomialModel.witt_of_head_tail p 1
                fun j => v' (v.1, j)) : WittVector p A)).coeff
              ((v.2 : ℕ) + 1)) Q := by
  classical
  refine ⟨fun N hQ => ?_, fun V hQ b => ?_, fun A _ f v' => ?_⟩
  · rcases subsingleton_or_nontrivial R with hR | hR
    · intro b hb
      exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
    have : CharP (IntegralPolynomialModel.polynomial_coordinate_ring R s m) p :=
      charP_of_injective_algebraMap (algebraMap K (IntegralPolynomialModel.polynomial_coordinate_ring R s m)).injective p
    rw [← mem_weighted_submodule_iff_1] at hQ ⊢
    rw [variable_substitution_eq_aeval]
    exact aeval_mem_weighted_submodule_2 _ _ _ (fun v => mem_weighted_polynomial_submodule_1 p _ i₀ v) hQ
  · have hφ (v : Fin s × Fin m) :
        universal_polynomial_coordinate p R m e i₀ v ∈ (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range :=
      ⟨universal_polynomial_coordinate p K m e i₀ v, by
        rw [universal_polynomial_coordinate, universal_polynomial_coordinate, ← WittVector.map_coeff, map_witt_vector_of_row_pair]
        simp [map_X]⟩
    rw [variable_substitution_eq_aeval, Q.as_sum, map_sum, coeff_sum]
    refine Submodule.sum_mem _ fun c _ => ?_
    rw [aeval_monomial, algebraMap_eq, coeff_C_mul]
    obtain ⟨P, hP⟩ := prod_mem (fun v _ => pow_mem (hφ v) _ :
      ∀ v ∈ c.support, universal_polynomial_coordinate p R m e i₀ v ^ c v ∈ _)
    rw [Finsupp.prod, ← hP, coeff_map, mul_comm, ← Algebra.smul_def]
    exact V.smul_mem _ (hQ c)
  · have hk : (eval₂Hom f v').comp (algebraMap R (IntegralPolynomialModel.polynomial_coordinate_ring R s m)) = f :=
      RingHom.ext fun r => by simp
    change eval₂Hom f v' (IntegralPolynomialModel.variable_substitution p R m e i₀ Q) = _
    rw [variable_substitution_eq_aeval, aeval_def, eval₂_comp_left, hk]
    congr 1
    funext v
    rw [Function.comp_apply, universal_polynomial_coordinate, ← WittVector.map_coeff, map_witt_vector_of_row_pair]
    simp [witt_vector_of_row_pair]

end ExplicitBounds_1.multivariate_polynomial_hypothesis_3
