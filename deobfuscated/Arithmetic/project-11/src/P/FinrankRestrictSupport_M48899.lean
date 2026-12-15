import P.BinaryWeights_M49390
import P.MemGradeIffWeightedHomogeneous_M06143

section

noncomputable section
namespace ExplicitBounds_1.PolynomialGrowthBounds
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem finrank_restrict_support {K : Type} [Field K] {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard :=
  Module.finrank_eq_nat_card_basis (basisRestrictSupport K s)

def point_x (n : ℕ) (u : RelationTerm (fun _ : Unit => n)) : RelationTerm (constant_pair n) := ⟨(0, u.1.2), u.2⟩

theorem point_x_injective (n : ℕ) : Function.Injective (point_x n) := by
  rintro ⟨⟨⟨⟩, j⟩, hj⟩ ⟨⟨⟨⟩, j'⟩, hj'⟩ h
  have : j = j' := congrArg (fun v : RelationTerm (constant_pair n) => v.1.2) h
  subst this
  rfl

theorem universal_support_coeff_eq_var {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K]
    (u : RelationTerm (fun _ : Unit => n)) :
    (exists_universal_support_polynomial p (constant_pair n) K 0).coeff u.1.2 = X (point_x n u) := by
  show (if h : u.1.2 < n then (X ⟨(0, u.1.2), h⟩ : Pol_101 K (constant_pair n)) else 0) = _
  exact dif_pos u.2

theorem monomial_mem_witt_coordinate_ideal {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K] {t : ℝ}
    (a : Mat_100 (constant_pair n)) (ha : t ≤ finrank_adjoin_le_card_of_galois_labels p binary_weights a) :
    monomial a (1 : K) ∈ witt_coordinate_ideal p K (constant_pair n) n (exists_universal_support_polynomial p (constant_pair n) K 0) t := by
  classical
  set b : Mat_100 (fun _ : Unit => n) :=
    Finsupp.comapDomain (point_x n) a (fun _ _ _ _ h => point_x_injective n h) with h_arg_12842
  set m : Mat_100 (constant_pair n) := Finsupp.mapDomain (point_x n) b with h_arg_5314
  have hm : ∀ u, m (point_x n u) = a (point_x n u) := fun u => by
    rw [h_arg_5314]
    have h1 : Finsupp.mapDomain (point_x n) b (point_x n u) = b u :=
        Finsupp.mapDomain_apply_of_injective (point_x_injective n) b u
    rw [h1, h_arg_12842]
    rfl
  have hrange : ∀ v : RelationTerm (constant_pair n), v.1.1 = 0 → ∃ u, point_x n u = v := fun v wed_100 =>
    ⟨⟨((), v.1.2), v.2⟩, Subtype.ext (Prod.ext wed_100.symm rfl)⟩
  have hle : m ≤ a := by
    intro v
    by_cases wed_100 : v.1.1 = 0
    · obtain ⟨u, rfl⟩ := hrange v wed_100
      exact (hm u).le
    · have h0 : Finsupp.mapDomain (point_x n) b v = 0 := Finsupp.mapDomain_notin_range b v (by
        rintro ⟨u, rfl⟩
        exact wed_100 rfl)
      rw [h_arg_5314, h0]
      exact Nat.zero_le _
  have h_loc_24824 : finrank_adjoin_le_card_of_galois_labels p binary_weights m = finrank_adjoin_le_card_of_galois_labels p 1 b := by
    rw [h_arg_5314]
    simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply]
    exact (Finsupp.sum_mapDomain_index
        (h := fun (i : RelationTerm (constant_pair n)) (c : ℕ) => c • (binary_weights i.1.1 * exists_monic_division_degree_bound p i))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)).trans
      (Finsupp.sum_congr fun u _ => by simp [binary_weights, point_x, exists_monic_division_degree_bound, constant_pair])
  have h_loc_5643 : finrank_adjoin_le_card_of_galois_labels p binary_weights (a - m) = 0 := by
    simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases wed_100 : v.1.1 = 0
    · obtain ⟨u, rfl⟩ := hrange v wed_100
      simp [hm u]
    · simp [binary_weights, wed_100]
  have hb : t ≤ finrank_adjoin_le_card_of_galois_labels p 1 b := by
    have log_height_add_le_of_finrank_le : finrank_adjoin_le_card_of_galois_labels p binary_weights ((a - m) + m) = finrank_adjoin_le_card_of_galois_labels p binary_weights (a - m) + finrank_adjoin_le_card_of_galois_labels p binary_weights m := by
      simp only [finrank_adjoin_le_card_of_galois_labels, map_add]
    rw [tsub_add_cancel_of_le hle] at log_height_add_le_of_finrank_le
    linarith
  have hgen : monomial m (1 : K) ∈ witt_coordinate_ideal p K (constant_pair n) n (exists_universal_support_polynomial p (constant_pair n) K 0) t := by
    apply Ideal.subset_span
    rw [SetLike.mem_coe, Submodule.mem_map]
    refine ⟨monomial b 1, ?_, ?_⟩
    · rw [weighted_polynomial_submodule_1, mem_restrictSupport_iff, support_monomial, if_neg one_ne_zero]
      simpa using hb
    · rw [AlgHom.toLinearMap_apply, ev, aeval_monomial, map_one, one_mul, h_arg_5314, monomial_eq, C_1,
        one_mul,
        Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      exact Finsupp.prod_congr fun u _ => congrArg (· ^ b u) (universal_support_coeff_eq_var u)
  have h := Ideal.mul_mem_left _ (monomial (a - m) (1 : K)) hgen
  rwa [monomial_mul, mul_one, tsub_add_cancel_of_le hle] at h

theorem mem_witt_coordinate_ideal_of_support {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K] {t : ℝ}
    (Q : Pol_101 K (constant_pair n)) (hQ : ∀ a ∈ Q.support, t ≤ finrank_adjoin_le_card_of_galois_labels p binary_weights a) :
    Q ∈ witt_coordinate_ideal p K (constant_pair n) n (exists_universal_support_polynomial p (constant_pair n) K 0) t := by
  rw [Q.as_sum]
  refine Ideal.sum_mem _ fun a ha => ?_
  have h := Ideal.mul_mem_left _ (C (Q.coeff a))
      (monomial_mem_witt_coordinate_ideal (K := K) a (hQ a ha))
  rwa [C_mul_monomial, mul_one] at h

theorem witt_relation_of_injective_maps {p : ℕ} [Fact p.Prime] {n d e ν : ℕ} {K : Type} [Field K]
    (σ : Fin d → Pol_101 K (constant_pair n) →ₐ[K] Pol_101 K (constant_pair n)) (l : Fin d → WittVector p (Pol_101 K (constant_pair n)))
    (hinj : ∀ i, Function.Injective (σ i))
    (exists_weighted_homogeneous_monic_relation : ∀ i (Q : Pol_101 K (constant_pair n)), Q ∈ weighted_polynomial_subspace p (constant_pair n) K 1 e → σ i Q ∈ weighted_polynomial_subspace p (constant_pair n) K 1 e)
    (ten_101 : ∀ i (Q : Pol_101 K (constant_pair n)), Q ∈ witt_coordinate_ideal p K (constant_pair n) n (exists_universal_support_polynomial p (constant_pair n) K 0) ν →
      σ i Q ∈ witt_coordinate_ideal p K (constant_pair n) n (l i) ν)
    (h : d * (filtered_adjoint_span p n e ν).ncard < (bounded_weight_indices p n e).ncard) :
    ∃ Q : Pol_101 K (constant_pair n), Q ≠ 0 ∧ Q ∈ weighted_polynomial_subspace p (constant_pair n) K 1 e ∧ ∀ i, Q ∈ witt_coordinate_ideal p K (constant_pair n) n
        (l i) ν := by
  classical
  have hfin : (bounded_weight_indices p n e).Finite := Set.finite_of_ncard_pos (by omega)
  haveI : Finite ↥(bounded_weight_indices p n e) := hfin.to_subtype
  haveI : FiniteDimensional K ↥(weighted_polynomial_subspace p (constant_pair n) K 1 e) :=
    Module.Finite.of_basis (basisRestrictSupport K (bounded_weight_indices p n e))
  have hWr : Module.finrank K ↥(weighted_polynomial_subspace p (constant_pair n) K 1 e) = (bounded_weight_indices p n e).ncard :=
    finrank_restrict_support (bounded_weight_indices p n e)
  have hcard : (bounded_weight_indices p n e \ filtered_adjoint_span p n e ν).ncard + (filtered_adjoint_span p n e ν).ncard =
      (bounded_weight_indices p n e).ncard :=
    Set.ncard_diff_add_ncard_of_subset (fun a ha => ha.1) hfin
  have h_loc_5772 : restrictSupport K (bounded_weight_indices p n e \ filtered_adjoint_span p n e ν) ≤ weighted_polynomial_subspace p (constant_pair n) K 1 e := by
    intro Q hQ
    have hs : (↑Q.support : Set (Mat_100 (constant_pair n))) ⊆ bounded_weight_indices p n e \ filtered_adjoint_span p n e ν := hQ
    exact (show (↑Q.support : Set (Mat_100 (constant_pair n))) ⊆ bounded_weight_indices p n e from hs.trans fun a ha => ha.1)
  let U : Fin d → Submodule K (Pol_101 K (constant_pair n)) := fun i =>
    (restrictSupport K (bounded_weight_indices p n e \ filtered_adjoint_span p n e ν)).map (σ i).toLinearMap
  have hUW : ∀ i, U i ≤ weighted_polynomial_subspace p (constant_pair n) K 1 e := by
    rintro i _ ⟨Q, hQ, rfl⟩
    exact exists_weighted_homogeneous_monic_relation i Q (h_loc_5772 hQ)
  have h_loc_3192 : ∀ i, Module.finrank K ↥(U i) = (bounded_weight_indices p n e \ filtered_adjoint_span p n e ν).ncard := fun i =>
    (Submodule.equivMapOfInjective _ (hinj i) _).finrank_eq.symm.trans (finrank_restrict_support _)
  have h_mem_1393 : ∀ i, ∀ Q ∈ U i, Q ∈ witt_coordinate_ideal p K (constant_pair n) n (l i) ν := by
    rintro i _ ⟨Q, hQ, rfl⟩
    refine ten_101 i Q (mem_witt_coordinate_ideal_of_support Q fun a ha => ?_)
    have hs : (↑Q.support : Set (Mat_100 (constant_pair n))) ⊆ bounded_weight_indices p n e \ filtered_adjoint_span p n e ν := hQ
    have ha' := hs (Finset.mem_coe.mpr ha)
    exact not_lt.mp fun hlt => ha'.2 ⟨ha'.1, hlt⟩
  have key : ∀ s : Finset (Fin d), Module.finrank K ↥(weighted_polynomial_subspace p (constant_pair n) K 1 e) ≤
      Module.finrank K ↥(weighted_polynomial_subspace p (constant_pair n) K 1 e ⊓ ⨅ i ∈ s, U i) + s.card *
          (filtered_adjoint_span p n e ν).ncard := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · have h0 : weighted_polynomial_subspace p (constant_pair n) K 1 e ⊓ ⨅ i ∈ (∅ : Finset (Fin d)), U i = weighted_polynomial_subspace p (constant_pair n) K 1 e :=
        by simp
      rw [h0, Finset.card_empty, zero_mul, add_zero]
    intro i s hi ih
    rw [Finset.iInf_insert, Finset.card_insert_of_notMem hi, add_one_mul]
    have hA : weighted_polynomial_subspace p (constant_pair n) K 1 e ⊓ (U i ⊓ ⨅ j ∈ s, U j) =
        (weighted_polynomial_subspace p (constant_pair n) K 1 e ⊓ ⨅ j ∈ s, U j) ⊓ U i := by
      rw [inf_comm (U i), inf_assoc]
    rw [hA]
    haveI : FiniteDimensional K ↥(weighted_polynomial_subspace p (constant_pair n) K 1 e ⊓ ⨅ j ∈ s, U j) :=
      Submodule.finiteDimensional_of_le inf_le_left
    haveI : FiniteDimensional K ↥(U i) := Submodule.finiteDimensional_of_le (hUW i)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (weighted_polynomial_subspace p (constant_pair n) K 1 e ⊓ ⨅ j ∈ s, U j) (U i)
    have h2 : Module.finrank K ↥((weighted_polynomial_subspace p (constant_pair n) K 1 e ⊓ ⨅ j ∈ s, U j) ⊔ U i) ≤
        Module.finrank K ↥(weighted_polynomial_subspace p (constant_pair n) K 1 e) :=
      Submodule.finrank_mono (sup_le inf_le_left (hUW i))
    have h3 := h_loc_3192 i
    generalize s.card * (filtered_adjoint_span p n e ν).ncard = k at *
    omega
  have hk := key Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hk
  have eva_108 : (weighted_polynomial_subspace p (constant_pair n) K 1 e ⊓ ⨅ i ∈ (Finset.univ : Finset (Fin d)), U i) ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hk
    generalize d * (filtered_adjoint_span p n e ν).ncard = k at *
    omega
  obtain ⟨Q, hQ, h_ne_zero_368⟩ := Submodule.exists_mem_ne_zero_of_ne_bot eva_108
  simp only [Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_univ, forall_const] at hQ
  exact ⟨Q, h_ne_zero_368, hQ.1, fun i => h_mem_1393 i Q (hQ.2 i)⟩

theorem prime_weight_criterion (n d e ν : ℕ)
    (h : ∀ (p : ℕ) [Fact p.Prime], d * (filtered_adjoint_span p n e ν).ncard < (bounded_weight_indices p n e).ncard) :
        exists_weighted_polynomial_in_witt_ideals n d e ν := by
  intro p _ α β hprim
  choose σ hinj exists_weighted_homogeneous_monic_relation ten_101 using fun i => witt_pair_ideal_transport_holds p n (α i) (β i) (hprim i)
  exact witt_relation_of_injective_maps σ (fun i => witt_pair_lift p n (α i) (β i)) hinj
      (fun i Q hQ => exists_weighted_homogeneous_monic_relation i e Q hQ)
    (fun i Q hQ => ten_101 i ν Q hQ) (h p)

end ExplicitBounds_1.PolynomialGrowthBounds
