import P.PolynomialConditionOfAuxiliaryBounds_M75506
import P.DisjointAverageNormDistBounds_M58801
import P.BoxParametrizationBot_M08473

section

noncomputable section
namespace ExplicitBounds_1.PolynomialGrowthBounds
open w_arith w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

private theorem mem_weight_filtration_of_le_3 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {dep : ι → ℕ} {ω : ι → ℝ}
    {γ γ' : ℝ} {P : Pol_101 K dep} (hP : P ∈ weighted_polynomial_subspace p dep K ω γ) (h : γ ≤ γ') : P ∈ weight_filtration_1 p dep K ω γ' :=
  mem_iff_support_weight_le.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 hP a ha).le.trans h

private theorem mem_weight_filtration_mono {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    {ω : ι → ℝ}
    {γ γ' : ℝ} {P : Pol_101 K dep} (hP : P ∈ weight_filtration_1 p dep K ω γ) (h : γ ≤ γ') : P ∈ weight_filtration_1 p dep K ω γ' :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hP a ha).trans h

private def extend_binary_relation (n : ℕ) (v : RelationTerm (constant_pair n)) : RelationTerm (fun _ : Fin 3 => n) :=
    ⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩

private theorem fin_index_injective (n : ℕ) : Function.Injective (extend_binary_relation n) := by
  rintro ⟨⟨i, j⟩, wed_100⟩ ⟨⟨i', j'⟩, hw⟩ h
  have h1 : (Fin.castSucc i, j) = (Fin.castSucc i', j') := congrArg Subtype.val h
  have hi : i = i' := Fin.castSucc_injective _ (congrArg Prod.fst h1)
  have hj : j = j' := congrArg Prod.snd h1
  subst hi hj
  rfl

private theorem ternary_witt_coeff_condition {p : ℕ} [Fact p.Prime] {n : ℕ} {γ : ℝ}
    {P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)}
    (hP : P ∈ weight_filtration_1 p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 γ) :
    binary_to_ternary_substitution p n P ∈ weight_filtration_1 p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 γ := by
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  have hs : (binary_to_ternary_substitution p n P).support = Finset.image
      (Finsupp.mapDomain (extend_binary_relation n)) P.support :=
    support_rename_of_injective (fin_index_injective n)
  rw [hs] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p (1 : Fin 3 → ℝ) (Finsupp.mapDomain (extend_binary_relation n) b) = finrank_adjoin_le_card_of_galois_labels p (1 : Fin 2 → ℝ) b := by
    simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index
        (h := fun (i : RelationTerm (fun _ : Fin 3 => n)) (c : ℕ) => c • ((1 : Fin 3 → ℝ) i.1.1 * exists_monic_division_degree_bound p i))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
    rfl
  rw [exists_weighted_homogeneous_monic_relation]
  exact mem_iff_support_weight_le.1 hP b hb

private theorem transform_variable {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    (l : ι)
    (hl : 0 < dep l) : disjoint_average_norm_dist_bounds p dep K (X l) = X (⟨(l, 0), hl⟩ : RelationTerm dep) ^ p ^ (dep l - 1) := by
  rw [disjoint_average_norm_dist_bounds, aeval_X]
  exact congrArg (· ^ p ^ (dep l - 1))
      (MultivariatePolynomialCoefficients.support_polynomial_top_coeff (p := p) (A := K) (⟨(l, 0), hl⟩ : RelationTerm dep))

private theorem rename_cast_witt_condition {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n)
    (g : MvPolynomial (Fin 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    binary_to_ternary_substitution p n (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) g) =
      disjoint_average_norm_dist_bounds p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (rename Fin.castSucc g) := by
  have form_nonneg_of_mem : 0 < n := hn
  have h : (binary_to_ternary_substitution p n).comp (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) =
      (disjoint_average_norm_dist_bounds p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)).comp (rename Fin.castSucc) := by
    refine algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, transform_variable i form_nonneg_of_mem, transform_variable
        (Fin.castSucc i) form_nonneg_of_mem]
    exact (map_pow (binary_to_ternary_substitution p n) _ _).trans
        (congrArg (· ^ p ^ (n - 1)) (rename_X (extend_binary_relation n) _))
  exact DFunLike.congr_fun h g

private theorem weight_single_1 {ι : Type} {p : ℕ} {dep : ι → ℕ} (ω : ι → ℝ) (v : RelationTerm dep) (m : ℕ) :
    finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.single v m) = m * (ω v.1.1 * exists_monic_division_degree_bound p v) := by
  rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply,
    Finsupp.sum_single_index (h := fun (i : RelationTerm dep) (c : ℕ) => c • (ω i.1.1 * exists_monic_division_degree_bound p i))
        (zero_smul _ _), nsmul_eq_mul]

private theorem coordinate_mem_weighted_subspace {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) (ω : Fin 3 → ℝ)
    (l : Fin 3) :
    disjoint_average_norm_dist_bounds p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X l) ∈ weighted_polynomial_subspace p (fun _ : Fin 3 => n)
            (PrimeLocalAnalysis.padic_matrix_set_transform p) ω (ω l) := by
  have form_nonneg_of_mem : 0 < n := hn
  have hb : disjoint_average_norm_dist_bounds p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X l) =
      monomial (Finsupp.single (⟨(l, 0), form_nonneg_of_mem⟩ : RelationTerm (fun _ : Fin 3 => n)) (p ^ (n - 1))) 1 := by
    rw [transform_variable l form_nonneg_of_mem]
    exact X_pow_eq_monomial
  refine mem_weighted_polynomial_subspace_iff.2 fun a ha => ?_
  rw [hb] at ha
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  refine (weight_single_1 ω _ _).trans ?_
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ]
    congr 1
    omega
  show ((p ^ (n - 1) : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) = ω l
  rw [Nat.cast_pow, zero_add, pow_one, hpn]
  field_simp

private theorem transform_mem_weight_filtration_2 {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn : 1 ≤ n) {g : MvPolynomial (Fin 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)}
    {m : ℕ} (hg : g.totalDegree ≤ m) : disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) g ∈ weight_filtration_1 p (constant_pair n)
        (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 m := by
  rw [← sum_homogeneousComponent g, map_sum]
  refine Submodule.sum_mem _ fun i hi => mem_weight_filtration_of_le_3
    (homogeneous_transform_mem (fun _ => hn) (homogeneousComponent_isHomogeneous i g)) ?_
  have := Finset.mem_range.1 hi
  exact_mod_cast (by omega : i ≤ m)

private theorem submodule_mul_mono_both {R A : Type} [CommSemiring R] [Semiring A] [Algebra R A]
    {M N P Q : Submodule R A}
    (h₁ : M ≤ P) (h₂ : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul (h₁ hm) (h₂ hn)

private theorem weighted_submodule_mul {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    {M : Submodule K (Pol_101 K fun _ : Fin 3 => n)} {a b : ℝ} {N c : Pol_101 K fun _ : Fin 3 => n}
    (hN : N ∈ M * weight_filtration_1 p (fun _ : Fin 3 => n) K 1 a) (hc : c ∈ weight_filtration_1 p (fun _ : Fin 3 => n) K 1 b) :
    N * c ∈ M * weight_filtration_1 p (fun _ : Fin 3 => n) K 1 (a + b) := by
  have h : M * weight_filtration_1 p (fun _ : Fin 3 => n) K 1 a * weight_filtration_1 p (fun _ : Fin 3 => n) K 1 b ≤
      M * weight_filtration_1 p (fun _ : Fin 3 => n) K 1 (a + b) := by
    rw [mul_assoc]
    exact submodule_mul_mono_both le_rfl (Submodule.mul_le.2 fun x hx y hy => mul_mem_weight_filtration_add_2 hx hy)
  exact h (Submodule.mul_mem_mul hN hc)

private theorem associated_submodule_mono_of_le {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : WittCoordinateLift p Unit (Pol_101 K fun _ : Fin 3 => n)) (h : k ≤ k') : associated_submodule_2 p K n k r ≤ associated_submodule_2 p K n k' r := by
  refine Submodule.map_mono (inf_le_inf_left _ fun x hx => mem_weight_filtration_mono hx ?_)
  exact_mod_cast h

theorem padic_polynomial_estimate (hB : binary_homogeneous_bezout_bounds) {p : ℕ} [Fact p.Prime] {n k K e H δ : ℕ}
    {c lam s γ₀ : ℝ}
    {F : MvPolynomial (Fin 2) ℤ} {Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)}
        {f : MvPolynomial (Fin 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)}
    {τ : Fin 3 → ℝ} (hn : 1 ≤ n) (eq_zero_of_rat_mul_integral : f ≠ 0) (hf : f.IsHomogeneous δ) (hδ : δ + K ≤ H)
        (hk : 5 * H + e ≤ k)
    (hQ : Q ∈ weighted_polynomial_subspace p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 e)
        (h_loc_11879 : disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) f ∈ polynomial_threshold_ideal p c Q)
    (h0 : ∀ I : Mat_100 (constant_pair n), finrank_adjoin_le_card_of_galois_labels p 1 I ≤ c →
      ∃ P ∈ null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (witt_lift_of_bivariate_polynomial p n F) τ (initial_tail_weight γ₀ (lam * (4 * H * (1 + s))))
          (fun j f => disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (initial_or_shifted_pair j f)) ^ initial_degree_pair K
          (3 * H) j f) 1,
        binary_to_ternary_substitution p n
            (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1) ^ K * D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I Q) - P ∈
          associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (K + e) (witt_lift_of_bivariate_polynomial p n F) * weight_filtration_1 p (fun _ : Fin 3 => n)
              (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (K + e))
    (h_le_4907 : τ 0 ≤ (1 + s) * lam) (hτ1 : τ 1 ≤ (1 + s) * lam) :
    disjoint_average_norm_dist_bounds p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 0 * X 1) ^ (2 * H) ∈
      null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (witt_lift_of_bivariate_polynomial p n F) τ (initial_tail_weight γ₀ (lam * (4 * H * (1 + s))))
          (fun j f => disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (initial_or_shifted_pair j f)) ^ initial_degree_pair K
          (3 * H) j f) 2 := by
  have h_loc_23798 : (5 * H + e : ℝ) ≤ k := by exact_mod_cast hk
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have h_loc_5482 : ∀ ω : Fin 3 → ℝ, disjoint_average_norm_dist_bounds p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 0 * X 1) ^ (2 * H) ∈
      weighted_polynomial_subspace p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) ω (((2 * H : ℕ) : ℝ) * (ω 0 + ω 1)) := fun ω => by
    rw [map_mul]
    exact pow_mem_weighted_polynomial_subspace (mul_mem_filtration_add (coordinate_mem_weighted_subspace hn ω 0) (coordinate_mem_weighted_subspace hn ω 1)) _
  have core : ∀ a : MvPolynomial (Fin 2) (PrimeLocalAnalysis.padic_matrix_set_transform p), a.totalDegree ≤ 4 * H →
      binary_to_ternary_substitution p n (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (a * (X 1 ^ (H - δ) * f))) ∈
        (associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (witt_lift_of_bivariate_polynomial p n F) ⊔
          null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (witt_lift_of_bivariate_polynomial p n F) τ (initial_tail_weight γ₀ (lam * (4 * H * (1 + s))))
              (fun j f => disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (initial_or_shifted_pair j f)) ^ initial_degree_pair
              K (3 * H) j f) 1) *
          weight_filtration_1 p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k := by
    intro a ha
    have hfe : disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) f ∈ weighted_polynomial_subspace p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 δ :=
      homogeneous_transform_mem (fun _ => hn) hf
    have hlo_136 := exists_filtered_derivative_representation hQ hfe h_loc_11879
    set c₀ := disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1 ^ (H - δ) * a) with hc₀
    have heq : disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (a * (X 1 ^ (H - δ) * f)) = c₀ * disjoint_average_norm_dist_bounds p (constant_pair n)
        (PrimeLocalAnalysis.padic_matrix_set_transform p) f := by
      rw [hc₀, ← map_mul]
      congr 1
      ring
    rw [heq]
    generalize disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) f = B at hlo_136 ⊢
    induction hlo_136 using Submodule.span_induction with
    | zero => rw [mul_zero c₀, map_zero (binary_to_ternary_substitution p n)]; exact Submodule.zero_mem _
    | add x y _ _ hx hy
        => rw [mul_add c₀ x y, map_add (binary_to_ternary_substitution p n)]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx
        => rw [mul_smul_comm r c₀ x, map_smul
        (binary_to_ternary_substitution p n)]; exact Submodule.smul_mem _ r hx
    | mem x hx =>
      obtain ⟨I, hI, A, hA, rfl⟩ := hx
      obtain ⟨P, hP, hR⟩ := h0 I hI
      set C := binary_to_ternary_substitution p n (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1 ^ (H - δ - K) * a) * A)
          with hC
      have ten_101 : (X 1 : MvPolynomial (Fin 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)) ^ (H - δ) = X 1 ^ K * X 1 ^
          (H - δ - K) := by
        rw [← pow_add]
        congr 1
        omega
      have hsplit : binary_to_ternary_substitution p n (c₀ * (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I Q * A)) =
          binary_to_ternary_substitution p n (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1) ^ K * D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I Q)
              * C := by
        rw [hC, ← map_mul (binary_to_ternary_substitution p n), hc₀, ten_101]
        refine congrArg (binary_to_ternary_substitution p n) ?_
        simp only [map_mul, map_pow]
        ring
      have h_mem_1820 : C ∈ weight_filtration_1 p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((5 * H - K : ℕ) : ℝ) := by
        refine ternary_witt_coeff_condition
            (mem_weight_filtration_mono (mul_mem_weight_filtration_add_2 (transform_mem_weight_filtration_2 hn (m := H - δ - K + 4 * H) ?_) hA) ?_)
        · exact (totalDegree_mul _ _).trans (add_le_add (totalDegree_X_pow _ _).le ha)
        · rw [← Nat.cast_add]
          exact Nat.cast_le.2 (by omega)
      rw [hsplit, ← sub_add_cancel
          (binary_to_ternary_substitution p n
          (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 1) ^ K * D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I Q)) P,
        add_mul _ P C]
      refine Submodule.add_mem _ ?_ ?_
      · have h1 := weighted_submodule_mul hR h_mem_1820
        have h2 : associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (K + e) (witt_lift_of_bivariate_polynomial p n F) * weight_filtration_1 p
            (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1
            ((K : ℝ) + e + ((5 * H - K : ℕ) : ℝ)) ≤
            associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (witt_lift_of_bivariate_polynomial p n F) * weight_filtration_1 p (fun _ : Fin 3 => n)
                (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k :=
          submodule_mul_mono_both (associated_submodule_mono_of_le _ (by omega)) fun x hx => mem_weight_filtration_mono hx (by
            have : K + e + (5 * H - K) ≤ k := by omega
            exact_mod_cast this)
        exact submodule_mul_mono_both le_sup_left le_rfl (h2 h1)
      · refine Submodule.mul_mem_mul (Submodule.mem_sup_right hP) (mem_weight_filtration_mono h_mem_1820 ?_)
        have : 5 * H - K ≤ k := by omega
        exact_mod_cast this
  obtain ⟨⟨a, b, ha, hb, hab⟩, ⟨a', b', ha', hb', hab'⟩⟩ := hB (PrimeLocalAnalysis.padic_matrix_set_transform p) f δ H eq_zero_of_rat_mul_integral hf
      (by omega)
  have place : ∀ (w : Fin 2) (a b : MvPolynomial (Fin 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)), a.totalDegree ≤ 4 * H →
      b.totalDegree ≤ 4 * H → (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * f) + b * X w ^ (3 * H) →
      disjoint_average_norm_dist_bounds p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 0 * X 1) ^ (2 * H) ∈
        (Submodule.span
            (PrimeLocalAnalysis.padic_matrix_set_transform p)
            {disjoint_average_norm_dist_bounds p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (Fin.castSucc w)) ^ (3 * H)} ⊔
          associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (witt_lift_of_bivariate_polynomial p n F) ⊔
          null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (witt_lift_of_bivariate_polynomial p n F) τ (initial_tail_weight γ₀ (lam * (4 * H * (1 + s))))
              (fun j f => disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (initial_or_shifted_pair j f)) ^ initial_degree_pair
              K (3 * H) j f) 1) *
          weight_filtration_1 p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k := by
    intro w a b ha hb hw
    have hE : disjoint_average_norm_dist_bounds p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 0 * X 1) ^ (2 * H) =
        binary_to_ternary_substitution p n (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (a * (X 1 ^ (H - δ) * f))) +
          disjoint_average_norm_dist_bounds p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (Fin.castSucc w)) ^ (3 * H) *
            binary_to_ternary_substitution p n (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) b) := by
      have e1 : disjoint_average_norm_dist_bounds p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X 0 * X 1) ^ (2 * H) =
          binary_to_ternary_substitution p n (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) ((X 0 * X 1) ^ (2 * H))) := by
        rw [rename_cast_witt_condition hn]
        simp
      have e2 : binary_to_ternary_substitution p n (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X w ^ (3 * H))) =
          disjoint_average_norm_dist_bounds p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (Fin.castSucc w)) ^ (3 * H) := by
        rw [rename_cast_witt_condition hn]
        simp
      rw [e1, hw, map_add, map_add, map_mul (disjoint_average_norm_dist_bounds p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) b, map_mul
          (binary_to_ternary_substitution p n), e2]
      ring
    rw [hE]
    refine Submodule.add_mem _
        (submodule_mul_mono_both (sup_le_sup_right le_sup_right _) le_rfl (core a ha)) ?_
    refine Submodule.mul_mem_mul
        (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (ternary_witt_coeff_condition (mem_weight_filtration_mono (transform_mem_weight_filtration_2 hn hb) ?_))
    have : 4 * H ≤ k := by omega
    exact_mod_cast this
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩)
  · refine mem_weight_filtration_of_le_3 (h_loc_5482 1) ?_
    simp only [Pi.one_apply]
    push_cast
    nlinarith
  · refine mem_weight_filtration_of_le_3 (h_loc_5482 τ) ?_
    show ((2 * H : ℕ) : ℝ) * (τ 0 + τ 1) ≤ lam * (4 * H * (1 + s))
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h_le_4907 hτ1) (by positivity : (0 : ℝ) ≤ 2 * H)]
  · refine (Submodule.mem_iInf _).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · have h := place 0 a' b' ha' hb' hab'
      have hU : disjoint_average_norm_dist_bounds p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)
          (MvPolynomial.map (Int.castRingHom _) (initial_or_shifted_pair 1 0)) ^
          initial_degree_pair K (3 * H) 1 0 = disjoint_average_norm_dist_bounds p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (Fin.castSucc 0)) ^
              (3 * H) := by
        show disjoint_average_norm_dist_bounds p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)
            (MvPolynomial.map (Int.castRingHom _) (X 0)) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h
    · have h := place 1 a b ha hb hab
      have hU : disjoint_average_norm_dist_bounds p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)
          (MvPolynomial.map (Int.castRingHom _) (initial_or_shifted_pair 1 1)) ^
          initial_degree_pair K (3 * H) 1 1 = disjoint_average_norm_dist_bounds p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (Fin.castSucc 1)) ^
              (3 * H) := by
        show disjoint_average_norm_dist_bounds p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)
            (MvPolynomial.map (Int.castRingHom _) (X 1)) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h

end ExplicitBounds_1.PolynomialGrowthBounds
