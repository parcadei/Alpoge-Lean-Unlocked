import P.PolynomialConditionOfAuxiliaryBounds_M75506
import P.MemIffSupportWeightLe_M28137
import P.ExistsUniformTraceBound_M44118
import Q.ArithmeticAction_M31110

noncomputable section
namespace ExplicitBounds_1.PolynomialGrowthBounds
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section witt_coordinate_ideal
variable {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {n : ℕ}
  {f : WittVector p (Pol_101 K dep)}

omit [Fact p.Prime] in
theorem weight_single_relation (v : RelationTerm dep) :
    finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.single v 1) = (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1 := by
  rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, one_smul, Pi.one_apply, one_mul, exists_monic_division_degree_bound]

theorem one_mem_witt_ideal_of_nonpos {t : ℝ} (ht : t ≤ 0) : (1 : Pol_101 K dep) ∈ witt_coordinate_ideal p K dep n f t := by
  refine Ideal.subset_span (Submodule.mem_map.2 ⟨1, ?_, by simp⟩)
  rw [mem_filtration_iff_support]
  intro a ha
  have h0 : a = 0 := by
    by_contra h
    exact (MvPolynomial.mem_support_iff.1 ha) (by rw [MvPolynomial.coeff_one, if_neg (Ne.symm h)])
  subst h0
  simpa [finrank_adjoin_le_card_of_galois_labels] using ht

theorem mem_witt_coordinate_ideal_of_nonpos {t : ℝ} (ht : t ≤ 0) (Q : Pol_101 K dep) : Q ∈ witt_coordinate_ideal p K dep n f t := by
  simpa using (witt_coordinate_ideal p K dep n f t).mul_mem_left Q (one_mem_witt_ideal_of_nonpos ht)

theorem witt_coordinate_ideal_antitone {s t : ℝ} (h : s ≤ t) : witt_coordinate_ideal p K dep n f t ≤ witt_coordinate_ideal p K dep n f s := by
  unfold witt_coordinate_ideal
  refine Ideal.span_mono (SetLike.coe_subset_coe.2 (Submodule.map_mono fun Q hQ => ?_))
  rw [mem_filtration_iff_support] at hQ ⊢
  exact fun a ha => h.trans (hQ a ha)

theorem witt_coordinate_ideal_mul_le (s t : ℝ) :
    witt_coordinate_ideal p K dep n f s * witt_coordinate_ideal p K dep n f t ≤ witt_coordinate_ideal p K dep n f (s + t) := by
  unfold witt_coordinate_ideal
  rw [Ideal.span_mul_span']
  refine Ideal.span_mono ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨B, hB, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨A * B, mul_mem_weighted_submodule hA hB, by simp⟩

theorem coeff_mem_witt_coordinate_ideal {j : ℕ} (hj : j < n) :
    f.coeff j ∈ witt_coordinate_ideal p K dep n f ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  refine Ideal.subset_span (Submodule.mem_map.2
    ⟨(X (⟨((), j), hj⟩ : RelationTerm (fun _ : Unit => n)) : Pol_101 K (fun _ : Unit => n)), ?_,
    by rw [AlgHom.toLinearMap_apply]; exact ev_variable _ _⟩)
  rw [mem_filtration_iff_support]
  intro a ha
  erw [support_X, Finset.mem_singleton] at ha
  subst ha
  exact (weight_single_relation (p := p) (dep := fun _ : Unit => n)
      (⟨((), j), hj⟩ : RelationTerm (fun _ : Unit => n))).ge

variable (p K dep n f) in
def filtered_polynomial_subgroup (t : ℝ) : AddSubgroup (Pol_101 (Pol_101 K dep) dep) where
  carrier := {G | ∀ J : Mat_100 dep, G.coeff J ∈ witt_coordinate_ideal p K dep n f (t - finrank_adjoin_le_card_of_galois_labels p 1 J)}
  zero_mem' := by
    intro J
    rw [show (0 : Pol_101 (Pol_101 K dep) dep).coeff J = 0 from map_zero (lcoeff (Pol_101 K dep) J)]
    exact zero_mem _
  add_mem' := by
    intro G H hG hH J
    rw [show (G + H).coeff J = G.coeff J + H.coeff J from map_add (lcoeff (Pol_101 K dep) J) G H]
    exact add_mem (hG J) (hH J)
  neg_mem' := by
    intro G hG J
    rw [show (-G).coeff J = -G.coeff J from map_neg (lcoeff (Pol_101 K dep) J) G]
    exact neg_mem (hG J)

theorem coeff_mem_witt_ideal {t : ℝ} {G : Pol_101 (Pol_101 K dep) dep} :
    G ∈ filtered_polynomial_subgroup p K dep n f t ↔ ∀ J : Mat_100 dep, G.coeff J ∈ witt_coordinate_ideal p K dep n f (t - finrank_adjoin_le_card_of_galois_labels p 1 J) :=
        Iff.rfl

theorem mem_filtered_polynomial_subgroup {t : ℝ} (ht : t ≤ 0)
    (G : Pol_101 (Pol_101 K dep) dep) : G ∈ filtered_polynomial_subgroup p K dep n f t :=
  coeff_mem_witt_ideal.2 fun J => mem_witt_coordinate_ideal_of_nonpos
    (by linarith [degree_nonneg_of_effective (p := p) (ω := (1 : ι → ℝ)) (fun _ => zero_le_one) J]) _

theorem filtered_polynomial_subgroup_antitone {s t : ℝ} (h : s ≤ t) : filtered_polynomial_subgroup p K dep n f t ≤ filtered_polynomial_subgroup p K dep n f s :=
  fun _ hG => coeff_mem_witt_ideal.2 fun J => witt_coordinate_ideal_antitone (by linarith) (coeff_mem_witt_ideal.1 hG J)

theorem mul_mem_filtered_polynomial_subgroup {s t : ℝ} {G H : Pol_101 (Pol_101 K dep) dep} (hG : G ∈ filtered_polynomial_subgroup p K dep n f s)
    (hH : H ∈ filtered_polynomial_subgroup p K dep n f t) : G * H ∈ filtered_polynomial_subgroup p K dep n f (s + t) := by
  classical
  rw [coeff_mem_witt_ideal]
  intro J
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun x hx => ?_
  have blo_104 : x.1 + x.2 = J := by simpa using hx
  have hd : s + t - finrank_adjoin_le_card_of_galois_labels p 1 J = (s - finrank_adjoin_le_card_of_galois_labels p 1 x.1) + (t - finrank_adjoin_le_card_of_galois_labels p 1 x.2) := by
    rw [← blo_104, support_partial_degree_add]
    ring
  rw [hd]
  exact witt_coordinate_ideal_mul_le _ _ (Ideal.mul_mem_mul (coeff_mem_witt_ideal.1 hG x.1) (coeff_mem_witt_ideal.1 hH x.2))

theorem pow_mem_filtered_polynomial_subgroup {t : ℝ} {G : Pol_101 (Pol_101 K dep) dep} (hG : G ∈ filtered_polynomial_subgroup p K dep n f t) (k : ℕ) :
    G ^ k ∈ filtered_polynomial_subgroup p K dep n f (k * t) := by
  induction k with
  | zero => exact mem_filtered_polynomial_subgroup (by simp) _
  | succ k ih =>
    rw [pow_succ]
    have h := mul_mem_filtered_polynomial_subgroup ih hG
    rwa [show ((k + 1 : ℕ) : ℝ) * t = k * t + t by push_cast; ring]

theorem prod_mem_filtered_polynomial_subgroup {σ : Type} (s : Finset σ) (g : σ → Pol_101 (Pol_101 K dep) dep) (t : σ → ℝ)
    (h : ∀ i ∈ s, g i ∈ filtered_polynomial_subgroup p K dep n f (t i)) :
    ∏ i ∈ s, g i ∈ filtered_polynomial_subgroup p K dep n f (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact mem_filtered_polynomial_subgroup (by simp) _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_filtered_polynomial_subgroup (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end witt_coordinate_ideal

section linear
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {α β : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)}

variable (p n α β) in
def ring_filtration_of_submodules : MultivariatePolynomial_2.Mri_100 (Pol_101 (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) (constant_pair n)) where
  F x := filtered_polynomial_subgroup p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (witt_pair_lift p n α β) (-(x : ℝ) * p / (p : ℝ) ^ n)
  one := mem_filtered_polynomial_subgroup (by simp) _
  mul := by
    intro x y a b ha hb
    have h := mul_mem_filtered_polynomial_subgroup ha hb
    have e : -((x + y : ℤ) : ℝ) * p / (p : ℝ) ^ n = -(x : ℝ) * p / (p : ℝ) ^ n + -(y : ℝ) * p /
        (p : ℝ) ^ n := by
      push_cast
      ring
    change a * b ∈ filtered_polynomial_subgroup p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (witt_pair_lift p n α β)
        (-((x + y : ℤ) : ℝ) * p / (p : ℝ) ^ n)
    rw [e]
    exact h

theorem witt_pair_lift_bound (j : ℕ) : (ring_filtration_of_submodules p n α β).F (-1 * (p : ℤ) ^ j) =
    filtered_polynomial_subgroup p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (witt_pair_lift p n α β) ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  change filtered_polynomial_subgroup p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (witt_pair_lift p n α β)
      (-((-1 * (p : ℤ) ^ j : ℤ) : ℝ) * p / (p : ℝ) ^ n) = _
  congr 1
  push_cast
  ring

theorem witt_coeff_condition_of_submodules (m : ℕ) (a : WittVector p (Pol_101 (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) (constant_pair n))) :
    MultivariatePolynomial_2.witt_coefficient_condition (ring_filtration_of_submodules p n α β) 0 m a :=
  fun _ _ => mem_filtered_polynomial_subgroup (by simp) _

theorem universal_binary_witt_coeff_condition (m : ℕ) (l : Fin 2) :
    MultivariatePolynomial_2.witt_coefficient_condition (ring_filtration_of_submodules p n α β) (-1) m (exists_universal_support_polynomial p (constant_pair n) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) l) := by
  intro j _
  rw [witt_pair_lift_bound]
  by_cases hj : j < n
  · have hc : (exists_universal_support_polynomial p (constant_pair n) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) l).coeff j =
        (X (⟨(l, j), hj⟩ : RelationTerm (constant_pair n)) : Pol_101 (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) (constant_pair n)) := by
      simp [exists_universal_support_polynomial, constant_pair, hj]
    rw [hc, coeff_mem_witt_ideal]
    intro J
    erw [coeff_X']
    split_ifs with blo_104
    · subst blo_104
      exact one_mem_witt_ideal_of_nonpos (sub_nonpos.2
        (weight_single_relation (p := p) (dep := constant_pair n) (⟨(l, j), hj⟩ : RelationTerm (constant_pair n))).ge)
    · exact zero_mem _
  · have hc : (exists_universal_support_polynomial p (constant_pair n) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) l).coeff j = 0 := by
      simp [exists_universal_support_polynomial, constant_pair, hj]
    rw [hc]
    exact zero_mem _

theorem witt_pair_lift_filtration {m : ℕ} (hm : m < n) :
    MultivariatePolynomial_2.witt_coefficient_condition (ring_filtration_of_submodules p n α β) (-1) m
      (WittVector.map (C : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) →+* Pol_101 (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) (constant_pair n))
        (witt_pair_lift p n α β)) := by
  intro j hj
  rw [witt_pair_lift_bound, WittVector.map_coeff, coeff_mem_witt_ideal]
  intro J
  rw [coeff_C]
  split_ifs with blo_104
  · subst blo_104
    rw [show finrank_adjoin_le_card_of_galois_labels p 1 (0 : Mat_100 (constant_pair n)) = 0 by simp [finrank_adjoin_le_card_of_galois_labels], sub_zero]
    exact coeff_mem_witt_coordinate_ideal (hj.trans_lt hm)
  · exact zero_mem _

theorem witt_pair_lift_coeff_mem {j : ℕ} (hj : j < n) :
    eventually_distance_bound_of_rationality p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) ((witt_pair_lift p n α β).coeff j) ∈
      filtered_polynomial_subgroup p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (witt_pair_lift p n α β) ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have hα : ∀ γ : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p),
      WittVector.map (eventually_distance_bound_of_rationality p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) :
        Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) →+* Pol_101 (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) (constant_pair n))
        (WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n))) γ) =
      WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) (constant_pair n)))
          γ := by
    intro γ
    ext i
    simp [WittVector.map_coeff]
  have hα' : ∀ γ : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p),
      WittVector.map (C : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) →+* Pol_101 (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) (constant_pair n))
        (WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n))) γ) =
      WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) (constant_pair n)))
          γ := by
    intro γ
    ext i
    simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
  have ht : ∀ l : Fin 2, WittVector.truncate n
      (WittVector.map (eventually_distance_bound_of_rationality p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) :
        Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) →+* Pol_101 (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) (constant_pair n))
        (exists_universal_support_polynomial p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l)) =
      WittVector.truncate n
        (WittVector.map
            (C : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) →+* Pol_101 (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) (constant_pair n))
          (exists_universal_support_polynomial p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l) + exists_universal_support_polynomial p (constant_pair n) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) l) :=
    fun l => truncate_eval_universal_witt (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (dep := constant_pair n)
      (WittCoordinateLift.map (C : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) →+* Pol_101 (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) (constant_pair n))
        (exists_universal_support_polynomial p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) + exists_universal_support_polynomial p (constant_pair n) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n))) l
  have key : WittVector.truncate n
      (WittVector.map (eventually_distance_bound_of_rationality p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) :
        Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) →+* Pol_101 (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) (constant_pair n)) (witt_pair_lift p n α β)) =
      WittVector.truncate n
        (WittVector.map
            (C : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) →+* Pol_101 (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) (constant_pair n))
          (witt_pair_lift p n α β) +
        (WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) (constant_pair n))) α *
            exists_universal_support_polynomial p (constant_pair n) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) 0 +
          WittVector.map
              (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) (constant_pair n))) β *
            exists_universal_support_polynomial p (constant_pair n) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) 1)) := by
    simp only [witt_pair_lift, map_add, map_mul, hα, hα', ht]
    ring
  have hc : eventually_distance_bound_of_rationality p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) ((witt_pair_lift p n α β).coeff j) =
      (WittVector.map (C : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) →+* Pol_101 (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) (constant_pair n))
          (witt_pair_lift p n α β) +
        (WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) (constant_pair n))) α *
            exists_universal_support_polynomial p (constant_pair n) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) 0 +
          WittVector.map
              (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) (constant_pair n))) β *
            exists_universal_support_polynomial p (constant_pair n) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) 1)).coeff j := by
    have h := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) key
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff] at h
    exact h
  have hI : MultivariatePolynomial_2.witt_coefficient_condition (ring_filtration_of_submodules p n α β) (-1) j
      (WittVector.map (C : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) →+* Pol_101 (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) (constant_pair n))
          (witt_pair_lift p n α β) +
        (WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) (constant_pair n))) α *
            exists_universal_support_polynomial p (constant_pair n) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) 0 +
          WittVector.map
              (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) (constant_pair n))) β *
            exists_universal_support_polynomial p (constant_pair n) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) 1)) :=
    (witt_pair_lift_filtration hj).add ((((witt_coeff_condition_of_submodules j _).mul (universal_binary_witt_coeff_condition j 0)).add
      ((witt_coeff_condition_of_submodules j _).mul (universal_binary_witt_coeff_condition j 1))).ideal_morphism_transport (by norm_num))
  have h := hI j le_rfl
  rw [witt_pair_lift_bound] at h
  rw [hc]
  exact h

theorem witt_pair_evaluation_identity {ν : ℝ} {A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Unit => n)}
    (hA : A ∈ weighted_polynomial_submodule_1 p (fun _ : Unit => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ν) :
    eventually_distance_bound_of_rationality p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p)
            (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Unit => n) (fun _ => witt_pair_lift p n α β) A) ∈
      filtered_polynomial_subgroup p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (witt_pair_lift p n α β) ν := by
  rw [mem_filtration_iff_support] at hA
  have h_monic_17 : ∀ a ∈ A.support, eventually_distance_bound_of_rationality p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p)
      (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Unit => n) (fun _ => witt_pair_lift p n α β) (monomial a (A.coeff a))) ∈
        filtered_polynomial_subgroup p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (witt_pair_lift p n α β) ν := by
    intro a ha
    have height_bound_prod := prod_mem_filtered_polynomial_subgroup (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (dep := constant_pair n) (n := n)
      (f := witt_pair_lift p n α β) a.support
      (fun v => eventually_distance_bound_of_rationality p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) ((witt_pair_lift p n α β).coeff v.1.2) ^ a v)
      (fun v => (a v : ℝ) * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n))
      (fun v _ => pow_mem_filtered_polynomial_subgroup (witt_pair_lift_coeff_mem v.2) _)
    have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n) := by
      simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul, exists_monic_division_degree_bound]
    have heq : eventually_distance_bound_of_rationality p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Unit => n) (fun _ => witt_pair_lift p n α β) (monomial a (A.coeff a))) =
        algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) (constant_pair n)) (A.coeff a) *
          ∏ v ∈ a.support, eventually_distance_bound_of_rationality p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) ((witt_pair_lift p n α β).coeff v.1.2) ^ a v := by
      simp only [ev, aeval_monomial, map_mul, Finsupp.prod, map_prod, map_pow, AlgHom.commutes]
    rw [heq]
    refine filtered_polynomial_subgroup_antitone ?_ (mul_mem_filtered_polynomial_subgroup (mem_filtered_polynomial_subgroup (t := 0) le_rfl _) height_bound_prod)
    rw [zero_add, ← exists_weighted_homogeneous_monic_relation]
    exact hA a ha
  rw [A.as_sum, map_sum, map_sum]
  exact AddSubgroup.sum_mem _ h_monic_17
end linear

theorem prime_moment_estimate : deriv_mem_filtration_sub_weight := by
  intro p _ n α β Q ν c I hQ hI
  have hcop : eventually_distance_bound_of_rationality p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) Q ∈
      filtered_polynomial_subgroup p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (witt_pair_lift p n α β) ν := by
    unfold witt_coordinate_ideal at hQ
    refine Submodule.span_induction
      (p := fun x _ => eventually_distance_bound_of_rationality p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) x ∈
        filtered_polynomial_subgroup p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (witt_pair_lift p n α β) ν) ?_ ?_ ?_ ?_ hQ
    · intro x hx
      obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hx
      exact witt_pair_evaluation_identity hA
    · simp only [map_zero]
      exact zero_mem _
    · intro x y _ _ hx hy
      simp only [map_add]
      exact add_mem hx hy
    · intro r x _ hx
      simp only [smul_eq_mul, map_mul]
      have h := mul_mem_filtered_polynomial_subgroup
          (mem_filtered_polynomial_subgroup (t := 0) le_rfl (eventually_distance_bound_of_rationality p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) r)) hx
      rwa [zero_add] at h
  rw [derivation_eq_sum_pderiv_1]
  exact witt_coordinate_ideal_antitone (by linarith) (coeff_mem_witt_ideal.1 hcop I)

end ExplicitBounds_1.PolynomialGrowthBounds

end
