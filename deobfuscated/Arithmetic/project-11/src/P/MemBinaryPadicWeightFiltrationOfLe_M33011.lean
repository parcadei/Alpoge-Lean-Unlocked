import P.RecursiveDegreeBound_M88377

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.PolynomialIdentities_5
open w_arith
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section degrees
variable {p : ℕ} [Fact p.Prime] {σ : Type} {dep : σ → ℕ} {K : Type} [Field K] {ω : σ → ℝ}

theorem mem_binary_padic_weight_filtration_of_le {Q : Pol_101 K dep} {a b : ℝ} (hQ : Q ∈ weight_filtration_1 p dep K ω a) (h : a ≤ b) :
    Q ∈ weight_filtration_1 p dep K ω b :=
  mem_iff_support_weight_le.2 fun x hx => (mem_iff_support_weight_le.1 hQ x hx).trans h

theorem one_mem_weight_filtration : (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω 0 := by
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finrank_adjoin_le_card_of_galois_labels, map_zero]

theorem pow_mem_weight_filtration_2 {Q : Pol_101 K dep} {a : ℝ} (hQ : Q ∈ weight_filtration_1 p dep K ω a) (n : ℕ) :
    Q ^ n ∈ weight_filtration_1 p dep K ω (n * a) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact one_mem_weight_filtration
  | succ n ih =>
    rw [pow_succ]
    exact mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 ih hQ) (le_of_eq (by push_cast; ring))

theorem fin_prod_mem_weight_filtration_mul {ι : Type} (s : Finset ι) (f : ι → Pol_101 K dep) (a : ι → ℝ)
    (h : ∀ i ∈ s, f i ∈ weight_filtration_1 p dep K ω (a i)) : ∏ i ∈ s, f i ∈ weight_filtration_1 p dep K ω (∑ i ∈ s, a i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.prod_empty, Finset.sum_empty]
    exact one_mem_weight_filtration
  · intro i s hi ih h
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_weight_filtration_add_2 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem aeval_mem_weight_filtration_1 {τ : Type} (y : τ → Pol_101 K dep) {w : ℝ} (hw : 0 ≤ w)
    (hy : ∀ v, y v ∈ weight_filtration_1 p dep K ω w) (f : MvPolynomial τ K) :
    aeval y f ∈ weight_filtration_1 p dep K ω (w * f.totalDegree) := by
  have e : aeval y f = ∑ a ∈ f.support, aeval y (monomial a (f.coeff a)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [e]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  have hmem : (a.prod fun i k => y i ^ k) ∈ weight_filtration_1 p dep K ω (∑ i ∈ a.support, (a i : ℝ) * w) :=
    fin_prod_mem_weight_filtration_mul _ _ _ fun i _ => pow_mem_weight_filtration_2 (hy i) (a i)
  refine Submodule.smul_mem _ _ (mem_binary_padic_weight_filtration_of_le hmem ?_)
  have h1 := le_totalDegree ha
  rw [Finsupp.sum] at h1
  have h_loc_21736 : (∑ i ∈ a.support, (a i : ℝ)) ≤ f.totalDegree := by exact_mod_cast h1
  have h2 : ∑ i ∈ a.support, (a i : ℝ) * w = w * ∑ i ∈ a.support, (a i : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h2]
  exact mul_le_mul_of_nonneg_left h_loc_21736 hw

end degrees

section prime_measure_data_1
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} {K : Type} [Field K]
  {ω : σ → ℝ}

omit [Fintype σ] [DecidableEq σ] in
theorem lifted_variable_mem_weight_filtration_one (l : σ) :
    disjoint_average_norm_dist_bounds p (fun _ : σ => m + 1) K (X l) ∈ weight_filtration_1 p (fun _ : σ => m + 1) K ω (ω l) := by
  have e : disjoint_average_norm_dist_bounds p (fun _ : σ => m + 1) K (X l) =
      monomial (Finsupp.single (⟨(l, 0), Nat.succ_pos m⟩ : RelationTerm fun _ : σ => m + 1) (p ^ m)) 1 := by
    rw [disjoint_average_norm_dist_bounds, aeval_X, ← X_pow_eq_monomial]
    simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
    rw [dif_pos (Nat.succ_pos m)]
    rfl
  rw [e]
  refine mem_iff_support_weight_le.2 fun b hb => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key : ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1))) = ω l := by
    rw [zero_add, pow_one, Nat.cast_pow, pow_succ]
    field_simp
  have hw := Finsupp.weight_single (fun v : RelationTerm (fun _ : σ => m + 1) => ω v.1.1 * exists_monic_division_degree_bound p v)
    (⟨(l, 0), Nat.succ_pos m⟩ : RelationTerm fun _ : σ => m + 1) (p ^ m)
  rw [nsmul_eq_mul] at hw
  exact (hw.trans key).le

omit [Fact p.Prime] [Fintype σ] [DecidableEq σ] in
theorem coordinate_map_eq_aeval :
    disjoint_average_norm_dist_bounds p (fun _ : σ => m + 1) K = aeval fun l => disjoint_average_norm_dist_bounds p (fun _ : σ => m + 1) K (X l) :=
  algHom_ext fun l => by rw [aeval_X]

omit [Fact p.Prime] [Fintype σ] [DecidableEq σ] in
theorem polynomial_transform_constant (c : K) : disjoint_average_norm_dist_bounds p (fun _ : σ => m + 1) K (C c) = algebraMap K _ c := by
  rw [← (disjoint_average_norm_dist_bounds p (fun _ : σ => m + 1) K).commutes c, MvPolynomial.algebraMap_eq]

omit [Fintype σ] [DecidableEq σ] in
theorem mem_weight_filtration_of_degree_le {w : ℝ} (hw : 0 ≤ w) (hω : ∀ l, ω l ≤ w) (f : MvPolynomial σ K) :
    disjoint_average_norm_dist_bounds p (fun _ : σ => m + 1) K f ∈ weight_filtration_1 p (fun _ : σ => m + 1) K ω (w * f.totalDegree) := by
  rw [coordinate_map_eq_aeval]
  exact aeval_mem_weight_filtration_1 _ hw (fun v => mem_binary_padic_weight_filtration_of_le (lifted_variable_mem_weight_filtration_one v) (hω v)) f

omit [Fintype σ] [DecidableEq σ] in
theorem rename_mem_filtration {τ : Type} {w : ℝ} (hw : 0 ≤ w) (f : τ → σ) (hf : ∀ v, ω (f v) ≤ w)
    (P : MvPolynomial τ K) :
    disjoint_average_norm_dist_bounds p (fun _ : σ => m + 1) K (rename f P) ∈
      weight_filtration_1 p (fun _ : σ => m + 1) K ω (w * P.totalDegree) := by
  rw [coordinate_map_eq_aeval, aeval_rename]
  exact aeval_mem_weight_filtration_1 _ hw (fun v => mem_binary_padic_weight_filtration_of_le (lifted_variable_mem_weight_filtration_one (f v)) (hf v)) P

omit [Fintype σ] [DecidableEq σ] in
theorem eval_mem_witt_filtration (f : MvPolynomial σ K) {N : ℕ} (hf : f.totalDegree ≤ N) :
    disjoint_average_norm_dist_bounds p (fun _ : σ => m + 1) K f ∈ weight_filtration_1 p (fun _ : σ => m + 1) K 1 (N : ℝ) := by
  refine mem_binary_padic_weight_filtration_of_le (mem_weight_filtration_of_degree_le zero_le_one (fun _ => le_rfl) f) ?_
  rw [one_mul]
  exact_mod_cast hf

end prime_measure_data_1

section chain
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
  {rr : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → Pol_101 K fun _ : ι => n}

theorem submodule_mul_mono_both {A : Type} [CommRing A] [Algebra K A] {M N P Q : Submodule K A}
    (h₁ : M ≤ P) (h₂ : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

omit [Fact p.Prime] in
theorem weight_filtration_estimate_1 {j : ℕ} {x : Pol_101 K fun _ : ι => n} (h1 : x ∈ weight_filtration_1 p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ weight_filtration_1 p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ associated_submodule_2 p K n k rr ⊔ w_arith.null p K n k rr τ γ U j) *
      weight_filtration_1 p (fun _ : ι => n) K 1 k) :
    x ∈ w_arith.null p K n k rr τ γ U (j + 1) := by
  rw [w_arith.null]
  exact Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem filtration_of_component_bounds {d transfer_of_algebraic_independent_images : ℕ} (F : ℕ → Pol_101 K fun _ : ι => n) (hd : 1 ≤ d) (hk : 2 * transfer_of_algebraic_independent_images ≤ k)
    (h0 : F 0 ∈
      (w_arith.null p K n k rr τ γ U 1 ⊔ associated_submodule_2 p K n k rr) * weight_filtration_1 p (fun _ : ι => n) K 1 (transfer_of_algebraic_independent_images : ℝ))
    (hs : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ associated_submodule_2 p K n k rr ⊔
      Submodule.span K {F j}) * weight_filtration_1 p (fun _ : ι => n) K 1 (transfer_of_algebraic_independent_images : ℝ))
    (exists_weighted_homogeneous_monic_relation : ∀ j, 1 ≤ j → j ≤ d →
      F j ∈ weight_filtration_1 p (fun _ : ι => n) K 1 (k : ℝ) ∧ F j ∈ weight_filtration_1 p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ w_arith.null p K n k rr τ γ U (d + 1) := by
  have h_le_515 : (transfer_of_algebraic_independent_images : ℝ) ≤ k := by exact_mod_cast (by omega : transfer_of_algebraic_independent_images ≤ k)
  have h2 : (transfer_of_algebraic_independent_images : ℝ) + transfer_of_algebraic_independent_images ≤ k := by exact_mod_cast (by omega : transfer_of_algebraic_independent_images + transfer_of_algebraic_independent_images ≤ k)
  have hD : weight_filtration_1 p (fun _ : ι => n) K 1 (transfer_of_algebraic_independent_images : ℝ) ≤ weight_filtration_1 p (fun _ : ι => n) K 1 (k : ℝ) :=
    fun _ hx => mem_binary_padic_weight_filtration_of_le hx h_le_515
  have h_loc_1639 : weight_filtration_1 p (fun _ : ι => n) K 1 (transfer_of_algebraic_independent_images : ℝ) * weight_filtration_1 p (fun _ : ι => n) K 1 (transfer_of_algebraic_independent_images : ℝ) ≤
      weight_filtration_1 p (fun _ : ι => n) K 1 (k : ℝ) :=
    Submodule.mul_le.2 fun _ hQ _ hR => mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hQ hR) h2
  have key : ∀ j, 1 ≤ j → j ≤ d → F j ∈ w_arith.null p K n k rr τ γ U (j + 1) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ h_loc_2026
      obtain ⟨exists_normalized_moment_derivative, has_deriv_at_linear_mul_difference⟩ := exists_weighted_homogeneous_monic_relation (j + 1) (by omega) h_loc_2026
      refine weight_filtration_estimate_1 exists_normalized_moment_derivative has_deriv_at_linear_mul_difference fun f => ?_
      have hA : Submodule.span K {U (j + 1) f} ≤
          Submodule.span K {U (j + 1) f} ⊔ associated_submodule_2 p K n k rr ⊔ w_arith.null p K n k rr τ γ U (j + 1) :=
        le_sup_left.trans le_sup_left
      have hB : associated_submodule_2 p K n k rr ≤
          Submodule.span K {U (j + 1) f} ⊔ associated_submodule_2 p K n k rr ⊔ w_arith.null p K n k rr τ γ U (j + 1) :=
        le_sup_right.trans le_sup_left
      have hC : w_arith.null p K n k rr τ γ U (j + 1) ≤
          Submodule.span K {U (j + 1) f} ⊔ associated_submodule_2 p K n k rr ⊔ w_arith.null p K n k rr τ γ U (j + 1) :=
        le_sup_right
      have hF : Submodule.span K {F j} * weight_filtration_1 p (fun _ : ι => n) K 1 (transfer_of_algebraic_independent_images : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ associated_submodule_2 p K n k rr ⊔ w_arith.null p K n k rr τ γ U (j + 1)) *
            weight_filtration_1 p (fun _ : ι => n) K 1 (k : ℝ) := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have hs0 : Submodule.span K {F 0} ≤
              (w_arith.null p K n k rr τ γ U 1 ⊔ associated_submodule_2 p K n k rr) *
                weight_filtration_1 p (fun _ : ι => n) K 1 (transfer_of_algebraic_independent_images : ℝ) :=
            (Submodule.span_singleton_le_iff_mem _ _).2 h0
          calc Submodule.span K {F 0} * weight_filtration_1 p (fun _ : ι => n) K 1 (transfer_of_algebraic_independent_images : ℝ)
              ≤ (w_arith.null p K n k rr τ γ U 1 ⊔ associated_submodule_2 p K n k rr) *
                  weight_filtration_1 p (fun _ : ι => n) K 1 (transfer_of_algebraic_independent_images : ℝ) * weight_filtration_1 p (fun _ : ι => n) K 1 (transfer_of_algebraic_independent_images : ℝ) :=
                submodule_mul_mono_both hs0 le_rfl
            _ = (w_arith.null p K n k rr τ γ U 1 ⊔ associated_submodule_2 p K n k rr) *
                  (weight_filtration_1 p (fun _ : ι => n) K 1 (transfer_of_algebraic_independent_images : ℝ) * weight_filtration_1 p (fun _ : ι => n) K 1 (transfer_of_algebraic_independent_images : ℝ)) :=
                mul_assoc _ _ _
            _ ≤ _ := submodule_mul_mono_both (sup_le hC hB) h_loc_1639
        · have hs1 : Submodule.span K {F j} ≤
              Submodule.span K {U (j + 1) f} ⊔ associated_submodule_2 p K n k rr ⊔
                w_arith.null p K n k rr τ γ U (j + 1) :=
            ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega))).trans hC
          exact submodule_mul_mono_both hs1 hD
      have szp_100 : (Submodule.span K {U (j + 1) f} ⊔ associated_submodule_2 p K n k rr ⊔ Submodule.span K {F j}) *
          weight_filtration_1 p (fun _ : ι => n) K 1 (transfer_of_algebraic_independent_images : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ associated_submodule_2 p K n k rr ⊔ w_arith.null p K n k rr τ γ U (j + 1)) *
            weight_filtration_1 p (fun _ : ι => n) K 1 (k : ℝ) := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        exact sup_le (sup_le (submodule_mul_mono_both hA hD) (submodule_mul_mono_both hB hD)) hF
      exact szp_100 (hs j (by omega) f)
  exact key d hd le_rfl

end chain

end ExplicitBounds_1.EffectiveSubspace_1.PolynomialIdentities_5
