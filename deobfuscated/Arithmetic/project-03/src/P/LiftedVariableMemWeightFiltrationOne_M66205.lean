module
public import P.DifferentialGenericPoint_M19796

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith

private theorem arithmetic_product_nonneg (x : ℤ) : 0 ≤ derivation_finset_prod x := Real.log_nonneg (le_max_left _ _)

private theorem weight_filtration_mono {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : weight_filtration_1 p dep K ω γ ≤ weight_filtration_1 p dep K ω γ' :=
  fun _ hQ => mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

private theorem null_of_index_le (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k') (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)) (τ : ι → ℝ) {γ γ' : ℕ → ℝ}
    (hγ : ∀ j, γ j ≤ γ' j) (U : ℕ → φ → Pol_101 K fun _ : ι => n) :
    ∀ j, null p K n k r τ γ U j ≤ null p K n k' r τ γ' U j
  | 0 => le_rfl
  | j + 1 => by
    have hk' : weight_filtration_1 p (fun _ : ι => n) K 1 k ≤ weight_filtration_1 p (fun _ : ι => n) K 1 k' :=
      weight_filtration_mono (by exact_mod_cast hk)
    have h0 : associated_submodule_2 p K n k r ≤ associated_submodule_2 p K n k' r := by
      unfold associated_submodule_2
      exact Submodule.map_mono (inf_le_inf_left _ (weight_filtration_mono (by exact_mod_cast hk)))
    have ih := null_of_index_le p K n hk r τ hγ U j
    simp only [null]
    exact sup_le_sup ih (inf_le_inf (inf_le_inf hk' (weight_filtration_mono (hγ j)))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup le_rfl h0) ih) hk'))

private theorem lifted_variable_mem_weight_filtration_one (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (u : ι) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X u) ∈
      weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 1 := by
  have := Fintype.ofFinite ι
  classical
  have h := homogeneous_transform_mem (p := p) (dep := fun _ : ι => 2) (K := PrimeLocalAnalysis.padic_matrix_set_transform p)
    (fun _ => by norm_num) (isHomogeneous_X (PrimeLocalAnalysis.padic_matrix_set_transform p) u)
  exact mem_iff_support_weight_le.2 fun a ha => by rw [mem_weighted_polynomial_subspace_iff.1 h a ha]; norm_num

private theorem negligible_height_variable {ι : Type} (K Q : ℕ) (hK : 1 ≤ K) {J : ℝ} (blo_104 : 0 ≤ J) (u : ι) :
    has_negligible_height K Q J (X u : MvPolynomial ι ℤ) := by
  classical
  refine ⟨(totalDegree_X u).le.trans hK, fun m => ?_⟩
  rw [coeff_X]
  split_ifs <;> simpa [derivation_finset_prod] using blo_104

theorem multivariate_polynomial_criterion_30 : polynomial_block_condition := by
  intro h_loc_4318 h_arg_8552 h_arg_2418 ι _ _ V k hk η hη
  obtain ⟨T, k₁, p₀, blo_104⟩ := h_arg_8552 ι V (k + 1)
  obtain ⟨C₀, p₁, hT⟩ := h_arg_2418 ι V (k + 1) T k₁
  set C : ℝ := max C₀ 0 with hC
  set a : ℕ := ⌈(C + 1) / η⌉₊ + 1 with ha
  have ha0 : 0 < a := Nat.succ_pos _
  have h_le_1731 : C + 1 ≤ a * η := by
    have h1 : (C + 1) / η ≤ a := by
      rw [ha]; push_cast; exact (Nat.le_ceil _).trans (by linarith)
    rwa [div_le_iff₀ hη] at h1
  obtain ⟨k', hk'⟩ := hT a ha0
  set D : ℕ := ∑ i, (V.eqn i).totalDegree with hD
  set K : ℕ := k + k' + a + p₀ + p₁ + Fintype.card ι + Fintype.card V.dependent + D + 2 with h_loc_10744
  obtain ⟨J₀', Q, hQ⟩ := h_loc_4318 ι V.dependent Unit 2 1 K (by omega) (by omega)
    (by simp; omega) (by norm_num) (by omega) (by omega)
  set L : ℝ := ∑ i, ∑ m ∈ (V.eqn i).support, derivation_finset_prod ((V.eqn i).coeff m) with hL
  have h_lt_325 : 0 ≤ L := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun m _ => arithmetic_product_nonneg _
  refine ⟨max (max (J₀' : ℝ) (Q * L)) 1, ?_⟩
  intro J z τ u γ M hJ₀ hτ hz hzu hγ hM h_loc_19723 h_loc_9014 hP
  have hJ1 : 1 ≤ J := (le_max_right _ _).trans hJ₀
  have h_loc_16021 : 0 < J := by linarith
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  by_contra hlt
  push Not at hlt
  have h_loc_11949 : ∀ i, has_negligible_height K Q J (V.eqn i) ∧ eval z (V.eqn i) = 0 := by
    intro i
    refine ⟨⟨?_, fun m => ?_⟩, hz i⟩
    · have : (V.eqn i).totalDegree ≤ D :=
        Finset.single_le_sum (f := fun i => (V.eqn i).totalDegree) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      omega
    · have hm : derivation_finset_prod ((V.eqn i).coeff m) ≤ L := by
        by_cases hm : m ∈ (V.eqn i).support
        · calc derivation_finset_prod ((V.eqn i).coeff m) ≤ ∑ m ∈ (V.eqn i).support, derivation_finset_prod ((V.eqn i).coeff m) :=
                Finset.single_le_sum (f := fun m => derivation_finset_prod ((V.eqn i).coeff m))
                  (fun _ _ => arithmetic_product_nonneg _) hm
            _ ≤ L := Finset.single_le_sum
                (f := fun i => ∑ m ∈ (V.eqn i).support, derivation_finset_prod ((V.eqn i).coeff m))
                (fun _ _ => Finset.sum_nonneg fun _ _ => arithmetic_product_nonneg _) (Finset.mem_univ i)
        · rw [notMem_support_iff.1 hm]; simpa [derivation_finset_prod] using h_lt_325
      calc (Q : ℝ) * derivation_finset_prod ((V.eqn i).coeff m) ≤ Q * L :=
            mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
        _ ≤ J := (le_max_right _ _).trans ((le_max_left _ _).trans hJ₀)
  have h_le_8204 : derivation_finset_prod (z u) ≤ J / 4 := by
    have := (hτ u).1
    have := (hτ u).2.2
    nlinarith
  have h_loc_12721 : a * γ + C + 1 / (K : ℝ) ≤ a * (derivation_finset_prod (z u) / J) := by
    have h1 : γ + η < derivation_finset_prod (z u) / J := by rw [lt_div_iff₀ h_loc_16021]; exact hlt
    have h2 : 1 / (K : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hK1
    have h3 : (a : ℝ) * (γ + η) ≤ a * (derivation_finset_prod (z u) / J) :=
      mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg _)
    nlinarith
  obtain ⟨p, hp, h_loc_18412, h_loc_8746, h_loc_13536⟩ := hQ J z V.eqn (fun _ _ => X u) (fun _ _ => a) τ
    (fun _ => a * γ + C) M ((le_max_left _ _).trans ((le_max_left _ _).trans hJ₀))
    (fun l => ⟨(hτ l).1, (hτ l).2.2⟩) h_loc_11949
    (fun j _ => ⟨fun _ => ⟨negligible_height_variable K Q (by omega) h_loc_16021.le u, show a ≤ K by omega, by simpa using hzu,
        by simpa using h_le_8204⟩, fun x y h => (h (Subsingleton.elim x y)).elim,
      by positivity, by simpa using h_loc_12721⟩)
    hM (h_loc_9014.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ K by omega)) h_loc_16021.le))
  obtain ⟨P, R, h_loc_6280, h_loc_23653, h_loc_2914, hPz, hPR⟩ := hP p (by omega) h_loc_18412
  have hA : P - disjoint_average_norm_dist_bounds p _ _ (X u) * R ∈ weight_filtration_1 p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (k + 1 : ℕ) := by
    refine Submodule.sub_mem _ (weight_filtration_mono (by push_cast; linarith) h_loc_6280) ?_
    exact weight_filtration_mono (by push_cast; linarith) (mul_mem_weight_filtration_add_2 (lifted_variable_mem_weight_filtration_one p u) h_loc_23653)
  obtain ⟨B, hB, h_loc_24475⟩ := blo_104 p (by omega) _ hA fun S _ _ x hx => by
    rw [map_sub, hPR S x hx, sub_self]
  have hΔ : ¬ (p : ℤ) ∣ eval z V.Δ := fun h => h_loc_18412 (h.trans h_loc_19723)
  obtain ⟨P', hP', h_loc_13607⟩ := hk' p (by omega) τ (fun l => ⟨(hτ l).2.1, by linarith [(hτ l).2.2]⟩)
    u γ P R B (weight_filtration_mono (by push_cast; linarith) h_loc_6280)
    (weight_filtration_mono (by push_cast; linarith) h_loc_23653) h_loc_2914 hB h_loc_24475 z hz hΔ hPz
  apply h_loc_13607
  apply h_loc_13536
  have hmono := null_of_index_le p (PrimeLocalAnalysis.padic_matrix_set_transform p) 2 (show k' ≤ K by omega) (V.witt_constraint_polynomials p) τ
    (γ := fun _ => a * γ + C₀) (γ' := fun _ => a * γ + C)
    (fun _ => by linarith [le_max_left C₀ 0])
    (fun _ (_ : Unit) => disjoint_average_norm_dist_bounds p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X u) ^ a) 1 hP'
  simp only [map_X]
  exact hmono

end w_arith.AbelianHeights_1
