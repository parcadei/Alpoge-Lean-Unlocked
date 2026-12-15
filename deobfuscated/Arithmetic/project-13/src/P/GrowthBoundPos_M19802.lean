import P.MemLocalPolynomialSubmoduleIff_M76373

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1.PolynomialCoordinates_4.Over
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.DifferentialHypotheses
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)
variable [Pol_100]

namespace arithmetic_polynomial_specialization_1

section lists

theorem sum_map_mul_constant {α : Type} (L : List α) (w c : α → ℝ) (D : ℝ) (h : ∀ f ∈ L, c f = D) :
    (L.map fun f => w f * c f).sum = (L.map w).sum * D := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun f hf => h f (List.mem_cons_of_mem a hf)), h a (by simp), add_mul]

theorem sum_filter_eq_sum_ite_1 {α : Type} (L : List α) (q : α → Bool) (a : α → ℝ) :
    ((L.filter q).map a).sum = (L.map fun f => if q f = true then a f else 0).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    by_cases hq : q h = true
    · simp [hq, ih]
    · simp [hq, ih]

theorem sum_filtered_list_eq_finset_sum {α : Type} [Fintype α] (q : α → Bool) (a : α → ℝ) :
    (((Finset.univ : Finset α).toList.filter q).map a).sum =
      ∑ f ∈ Finset.univ.filter (fun f => q f = true), a f := by
  rw [sum_filter_eq_sum_ite_1, Finset.sum_filter]
  exact Finset.sum_map_toList _ _

end lists

section tangent_finrank_eq_trdeg_of_adjoin_eq_top
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → witt_vector_ring p}

theorem lattice_pair_comparison_nonneg (h1 : number_field_coefficient_condition_7) (x x' : BoundedLatticePairs (SevenIndexConstraint ι V)) : 0 ≤ lattice_pair_comparison p dep N y x x' :=
  (h1 p dep N y x x' x').2.2.1

theorem lattice_comparison_eq_zero_of_le (h1 : number_field_coefficient_condition_7) {x x' : BoundedLatticePairs (SevenIndexConstraint ι V)}
    (h : dual_lattice_submodule_1 p dep N y x' ≤ dual_lattice_submodule_1 p dep N y x) :
    lattice_pair_comparison p dep N y x x' = 0 :=
  (h1 p dep N y x x' x').2.2.2.2.1 h

theorem lattice_pair_comparison_triangle (h1 : number_field_coefficient_condition_7) (x x' x'' : BoundedLatticePairs (SevenIndexConstraint ι V)) :
    lattice_pair_comparison p dep N y x x'' ≤ lattice_pair_comparison p dep N y x x' + lattice_pair_comparison p dep N y x' x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.1

theorem lattice_pair_comparison_inf_le_add (h1 : number_field_coefficient_condition_7) (x x' x'' : BoundedLatticePairs (SevenIndexConstraint ι V)) :
    lattice_pair_comparison p dep N y x (x' ⊓ x'') ≤ lattice_pair_comparison p dep N y x x' + lattice_pair_comparison p dep N y x x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.2.1

theorem dual_lattice_atom_mono (hloc : weight_filtration_submodule_inclusion) {v w : V} {T T' : Finset ι} {θ : ℝ} (hT : T ⊆ T')
    (hc : ∀ l ∈ T, y v l = y w l) :
    dual_lattice_submodule_1 p dep N y (.atom (.t v T θ)) ≤ dual_lattice_submodule_1 p dep N y (.atom (.t w T' θ)) := by
  show (weight_filtration_submodule dep _ (y v) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (θ * N)).comap (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N).subtype ≤
    (weight_filtration_submodule dep _ (y w) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T') (θ * N)).comap (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N).subtype
  exact Submodule.comap_mono (hloc p dep (y v) (y w) T T' (θ * N)
      (fun l hl _ _ => by rw [hc l hl]) hT)

omit [Fintype ι] in
theorem dual_lattice_fold_le_of_mem {x₀ b : BoundedLatticePairs (SevenIndexConstraint ι V)} {l : List (BoundedLatticePairs (SevenIndexConstraint ι V))} (hb : b ∈ l) :
    dual_lattice_submodule_1 p dep N y (BoundedLatticePairs.fold_lattice_pairs x₀ l) ≤ dual_lattice_submodule_1 p dep N y b := by
  induction l with
  | nil => simp at hb
  | cons a t ih =>
    change dual_lattice_submodule_1 p dep N y a ⊓ dual_lattice_submodule_1 p dep N y (BoundedLatticePairs.fold_lattice_pairs x₀ t) ≤ dual_lattice_submodule_1 p dep N y b
    rcases List.mem_cons.1 hb with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (ih h)

end tangent_finrank_eq_trdeg_of_adjoin_eq_top

theorem uniform_complexity_add_bound {ι V : Type} {len : BoundedLatticePairs (SevenIndexConstraint ι V) → BoundedLatticePairs (SevenIndexConstraint ι V) → ℝ} {r : WeightedFiniteSupport ι V} {o : V}
    {dp : V → ι → ℝ} {e D : ℝ}
    (hR : ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g *
          (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + e)
    (hP : ∀ f ∈ r.pl, len r.S f.P = D) (hz : ∀ f ∈ r.pl, len r.S (.atom (.t r.z {f.ϖ} r.θ)) = 0) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D + e := by
  have h : (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum =
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D :=
    sum_map_mul_constant r.pl (fun f => dp r.z f.ϖ * f.g)
        (fun f => len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ))) D
      (fun f hf => by simp only [hP f hf, hz f hf, add_zero])
  rw [h] at hR
  exact hR

section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem prime_family_index_le (hn : 0 < n) (l : CompatibleLevelOperators ι κ φ s) : summand_degree ι κ φ n s l ≤ n := by
  rcases l with m | c | automorphy_factor_pow_ne_zero_and_continuous | wei_130 | u <;> simp [summand_degree]; omega

theorem inr_inr_inl_mem_level_indices (i j : Fin s) (f : φ) :
    (.inr (.inr (.inl (j, f))) : CompatibleLevelOperators ι κ φ s) ∈ (valuation_test_family κ i : Finset (CompatibleLevelOperators ι κ φ s)) := by
  simp [valuation_test_family]

theorem level_indices_mono {i j : Fin s} (h : j ≤ i) : (valuation_test_family κ j : Finset (CompatibleLevelOperators ι κ φ s)) ⊆ valuation_test_family κ i := by
  intro l hl
  rcases l with m | c | automorphy_factor_pow_ne_zero_and_continuous | ⟨j', m⟩ | u <;> simp [valuation_test_family] at hl ⊢
  exact hl.trans h

theorem base_indices_subset_level_indices (i : Fin s) : (compatible_level_operator_set κ : Finset (CompatibleLevelOperators ι κ φ s)) ⊆ valuation_test_family κ i := by
  intro l hl
  rcases l with m | c | automorphy_factor_pow_ne_zero_and_continuous | ⟨j', m⟩ | u <;> simp [valuation_test_family, compatible_level_operator_set] at hl ⊢

end spec

section values
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype κ] in
theorem witt_level_entry_compatibility {z : ι → witt_vector_ring p} {ρ : κ → MvPolynomial ι (witt_vector_ring p)} {pl : ℕ → ι}
    {v w : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k)} {l : CompatibleLevelOperators ι κ Unit s}
    (h : witt_level_entries (s := s) (k := k) n z ρ pl v l = witt_level_entries (s := s) (k := k) n z ρ pl w l) :
    witt_operator_eval (s := s) (k := k) n z ρ pl v l = witt_operator_eval (s := s) (k := k) n z ρ pl w l := by
  simp only [witt_operator_eval, WittCoordinateLift.frobenius_scaling_of_pow_mem_subring, h]

theorem witt_entries_of_relation_test (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι)
    {i j : Fin s}
    (h : j ≤ i) (l : CompatibleLevelOperators ι κ Unit s) (hl : l ∈ (valuation_test_family κ j : Finset (CompatibleLevelOperators ι κ Unit s))) :
    witt_level_entries (s := s) (k := k) n z ρ pl (.inr (.inl j)) l =
        witt_level_entries (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u
  all_goals first
    | rfl
    | (simp [valuation_test_family] at hl; simp [witt_level_entries, hl, hl.trans h])

theorem witt_entries_of_level_operator (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι)
    (i : Fin s)
    (l : CompatibleLevelOperators ι κ Unit s) (hl : l ∈ (compatible_level_operator_set κ : Finset (CompatibleLevelOperators ι κ Unit s))) :
    witt_level_entries (s := s) (k := k) n z ρ pl (.inl ()) l =
        witt_level_entries (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u <;> simp [compatible_level_operator_set] at hl <;> rfl

def level_operator_polynomial {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι) (i : Fin s) :
    CompatibleLevelOperators ι κ Unit s → MvPolynomial (Fin d) (witt_vector_ring p)
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, _))) => X (e (pl j))
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0

omit [Fintype κ] in
theorem eval_witt_operator_nat_cast {d : ℕ} (e : ι ≃ Fin d) (z : ι → witt_vector_ring p)
    (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (derivation_pairing ι n s k + 1)) (l : CompatibleLevelOperators ι κ Unit s) :
    eval (fun a => ((g (e.symm a) : ℕ) : witt_vector_ring p)) (level_operator_polynomial e ρ pl i l) =
      witt_level_entries (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u <;> simp only [level_operator_polynomial, witt_level_entries] <;>
      (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]

omit [Fintype κ] in
theorem eval_level_operator_polynomial {d : ℕ} (e : ι ≃ Fin d) {z : ι → witt_vector_ring p}
    {ρ : κ → MvPolynomial ι (witt_vector_ring p)}
    (pl : ℕ → ι) (i : Fin s) (hρ : ∀ c, eval z (ρ c) = 0) (l : CompatibleLevelOperators ι κ Unit s) :
    eval (fun a => z (e.symm a)) (level_operator_polynomial e ρ pl i l) =
      witt_level_entries (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u <;> simp only [level_operator_polynomial, witt_level_entries] <;>
      (try split_ifs) <;>
    simp [eval_rename, Function.comp_def, hρ]

end values

section main
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem dual_lattice_witt_eval (hloc : weight_filtration_submodule_inclusion) (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p))
    (pl : ℕ → ι) (N : ℝ)
    (i : Fin s) :
    dual_lattice_submodule_1 p (summand_degree ι κ Unit n s) N (witt_operator_eval (s := s) (k := k) n z ρ pl)
        (level_operator_lattice_pairs (ι := ι) (φ := Unit) (s := s) (k := k) κ n) ≤
      dual_lattice_submodule_1 p (summand_degree ι κ Unit n s) N (witt_operator_eval (s := s) (k := k) n z ρ pl)
          (level_lattice_pair (ι := ι) (φ := Unit) (k := k) κ n i) :=
  dual_lattice_atom_mono hloc (base_indices_subset_level_indices i) (fun l hl => witt_level_entry_compatibility (witt_entries_of_level_operator z ρ pl i l hl))

theorem dual_lattice_witt_eval_mono (hloc : weight_filtration_submodule_inclusion) (z : ι → witt_vector_ring p) (ρ : κ → MvPolynomial ι (witt_vector_ring p))
    (pl : ℕ → ι) (N : ℝ)
    {i j : Fin s} (h : j ≤ i) :
    dual_lattice_submodule_1 p (summand_degree ι κ Unit n s) N (witt_operator_eval (s := s) (k := k) n z ρ pl)
        (level_lattice_pair (ι := ι) (φ := Unit) (k := k) κ n j) ≤
      dual_lattice_submodule_1 p (summand_degree ι κ Unit n s) N (witt_operator_eval (s := s) (k := k) n z ρ pl)
          (level_lattice_pair (ι := ι) (φ := Unit) (k := k) κ n i) :=
  dual_lattice_atom_mono hloc (level_indices_mono h) (fun l hl => witt_level_entry_compatibility (witt_entries_of_relation_test z ρ pl h l hl))

theorem bounded_degree_vanishing_relations (hlo_136 : uniform_ternary_bound Pol_100.eq_zero_of_grid_vanishing) (hL : CountingScaleBounds ι κ Unit n s k) (hk : 1 ≤ k)
    (hn : 0 < n) {z : ι → witt_vector_ring p} {ρ : κ → MvPolynomial ι (witt_vector_ring p)} (pl : ℕ → ι)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) (hp : Pol_100.sz k < p) {N : ℝ}
    (hN : (Pol_100.sz k : ℝ) ≤ N)
    (i : Fin s) :
    dual_lattice_submodule_1 p (summand_degree ι κ Unit n s) N (witt_operator_eval (s := s) (k := k) n z ρ pl)
        (map_111 (ι := ι) (φ := Unit) (k := k) κ n i) ≤
      dual_lattice_submodule_1 p (summand_degree ι κ Unit n s) N (witt_operator_eval (s := s) (k := k) n z ρ pl)
          (level_lattice_pair (ι := ι) (φ := Unit) (k := k) κ n i) := by
  have hθ := hL.pos
  have hR : (0 : ℝ) < Pol_100.sz k := by exact_mod_cast
                                           (show 0 < Pol_100.sz k by have := Pol_100.exi_138 k; omega)
  have h_le_1119 : (0 : ℝ) < N := lt_of_lt_of_le hR hN
  have h_lt_654 : Pol_100.eq_zero_of_grid_vanishing (Fintype.card ι) n (polynomial_size_bound_5 k s) < p := lt_trans hL.eq_zero_of_grid_vanishing hp
  have hM : ((k : ℕ) : ℝ) * N ≤ ((polynomial_size_bound_5 k s : ℕ) : ℝ) * (period_point_functional k s * N) := by
    have h0 : (k : ℝ) / period_point_functional k s ≤ polynomial_size_bound_5 k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    nlinarith
  set e := Fintype.equivFin ι
  have exists_weighted_homogeneous_monic_relation : ∀ l, (level_operator_polynomial e ρ pl i l).totalDegree ≤ k := by
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
    · simp only [level_operator_polynomial, totalDegree_X]; exact hk
    · exact (totalDegree_rename_le _ _).trans (hρ c).1
    · simp only [level_operator_polynomial, totalDegree_X]; exact hk
    · simp only [level_operator_polynomial]
      split_ifs
      · rw [totalDegree_X]; exact hk
      · simp
    · simp [level_operator_polynomial]
  intro q hq
  change (q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit n s)) ∈ weight_filtration_submodule (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p)
    (witt_operator_eval (s := s) (k := k) n z ρ pl (.inr (.inl i))) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i)) (period_point_functional k s * N)
  have hQ : (q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit n s)) ∈ weight_filtration_1 p (summand_degree ι κ Unit n s)
      (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 N :=
    mem_iff_support_weight_le.2 fun a ha => (mem_weighted_submodule_iff_support.1 q.2 a ha).le
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ,
      (∀ a, 0 ≤ ω a ∧ ω a ≤ Pol_100.eq_zero_of_grid_vanishing (Fintype.card ι) n (polynomial_size_bound_5 k s)) →
      (q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit n s)) ∈ weight_filtration_submodule (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => n - summand_degree ι κ Unit n s l) fun l =>
            eval (fun a => ((ω a : ℤ) : witt_vector_ring p)) (level_operator_polynomial e ρ pl i l))
        (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i)) (period_point_functional k s * N + period_point_functional k s * N) := by
    intro ω hω
    let g₀ : ι → Fin (max_101 ι n s k + 1) := fun m =>
      ⟨(ω (e m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    let g : ι → Fin (derivation_pairing ι n s k + 1) := lift_exponent_index g₀
    have hg : ∀ a, ((ω a : ℤ) : witt_vector_ring p) = ((g (e.symm a) : ℕ) : witt_vector_ring p) := by
      intro a
      have h0 : ((g (e.symm a) : ℕ) : ℤ) = ω a := by
        conv_rhs => rw [← e.apply_symm_apply a]
        exact Int.toNat_of_nonneg (hω _).1
      rw [← h0, Int.cast_natCast]
    have exi_115 : (fun l => eval (fun a => ((ω a : ℤ) : witt_vector_ring p)) (level_operator_polynomial e ρ pl i l)) =
        witt_level_entries (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) := by
      funext l
      simp only [hg]
      exact eval_witt_operator_nat_cast e z ρ pl i g l
    rw [exi_115]
    unfold map_111 at hq
    have hmem := dual_lattice_fold_le_of_mem (p := p) (dep := summand_degree ι κ Unit n s) (N := N)
      (y := witt_operator_eval (s := s) (k := k) n z ρ pl) (List.mem_map.2 ⟨g₀, by simp, rfl⟩) hq
    change (q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (summand_degree ι κ Unit n s)) ∈ weight_filtration_submodule (summand_degree ι κ Unit n s) (PrimeLocalAnalysis.padic_matrix_set_transform p)
      (witt_operator_eval (s := s) (k := k) n z ρ pl (.inr (.inr (i, g)))) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (valuation_test_family κ i))
          (2 * period_point_functional k s * N) at hmem
    rwa [show 2 * period_point_functional k s * N = period_point_functional k s * N + period_point_functional k s * N by ring] at hmem
  have key := hlo_136 (Fintype.card ι) n (polynomial_size_bound_5 k s) p h_lt_654 (CompatibleLevelOperators ι κ Unit s) (summand_degree ι κ Unit n s)
    (level_operator_polynomial e ρ pl i) k (valuation_test_family κ i) N (period_point_functional k s * N) (period_point_functional k s * N) q (prime_family_index_le hn) exists_weighted_homogeneous_monic_relation
    (mul_pos hθ h_le_1119) hM hQ hgr (fun a => z (e.symm a))
  have h_loc_7497 : (fun l => eval (fun a => z (e.symm a)) (level_operator_polynomial e ρ pl i l)) =
      witt_level_entries (s := s) (k := k) n z ρ pl (.inr (.inl i)) :=
    funext (eval_level_operator_polynomial e pl i fun c => (hρ c).2)
  rw [h_loc_7497] at key
  exact key

end main

section regular_level_log_bounds

def distinguished_coordinate_monomial (k : ℕ) : ℝ := (k : ℝ) ^ 2 / (3 * assemble_modular_levels k)

def polynomial_height_factor (k s : ℕ) : ℝ := 1 / ((Pol_100.sz k : ℝ) * (tot_100 k s 1 * assemble_modular_levels k))

theorem growth_bound_pos {k : ℕ} (hk : 1 ≤ k) : 0 < assemble_modular_levels k := by
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast hk
  unfold assemble_modular_levels
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos matrix_comparison_of_local_data 2))

theorem degree_constant_div_sq_le_one {k : ℕ} (hk : 1 ≤ k) : assemble_modular_levels k / (k : ℝ) ^ 2 ≤ 1 := by
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ val_151
  rw [div_le_one (by linarith)]
  unfold assemble_modular_levels
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

theorem degree_coeff_bound_pos {k s j : ℕ} (hk : 1 ≤ k) (hj : j ≠ 0) : 0 < tot_100 k s j := by
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast hk
  unfold tot_100
  simp only [hj, ↓reduceIte]
  apply mul_pos
  · unfold centralizer_commute_image
    exact div_pos one_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (sq_nonneg _) matrix_comparison_of_local_data))
  · exact pow_pos (div_pos (growth_bound_pos hk) (pow_pos matrix_comparison_of_local_data 2)) _

theorem polynomial_weight_one_le {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : tot_100 k s 1 ≤ tot_100 k s j := by
  unfold tot_100
  simp only [one_ne_zero, show j ≠ 0 by omega, ↓reduceIte]
  apply mul_le_mul_of_nonneg_left _ (by unfold centralizer_commute_image; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (growth_bound_pos hk).le (sq_nonneg _)) (degree_constant_div_sq_le_one hk) (by omega)

end regular_level_log_bounds

end arithmetic_polynomial_specialization_1

open arithmetic_polynomial_specialization_1 in
theorem arithmetic_polynomial_specialization_holds : arithmetic_polynomial_specialization_1 := by
  intro h1 hloc hlo_136 ι κ _ _ n s k hι hκ hn hnk hL p _ z ρ pl x N dp dq hρ hp hN size_le_theta_pow factorial_smul_divided_power weight_difference_bound hR
  have hsk := hL.le
  have hk : 1 ≤ k := by omega
  have he := growth_bound_pos hk
  have hc1 : 0 < tot_100 k s 1 := degree_coeff_bound_pos hk one_ne_zero
  have hlo_118 : (0 : ℝ) < Pol_100.sz k := by exact_mod_cast
                                                (show 0 < Pol_100.sz k by have := Pol_100.exi_138 k; omega)
  have hA : 0 ≤ distinguished_coordinate_monomial k := div_nonneg (sq_nonneg _) (by linarith)
  have hE : 0 ≤ polynomial_height_factor k s := (one_div_pos.2 (mul_pos hlo_118 (mul_pos hc1 he))).le
  set Y := witt_operator_eval (s := s) (k := k) n z ρ pl
  have h_loc_11556 : ∀ (i : Fin s) (f : Unit), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) =
      dq i f := by
    intro i f
    cases f
    exact factorial_smul_divided_power i
  let r : ℕ → ℝ := fun j =>
    if h : j < s then lattice_pair_comparison p (summand_degree ι κ Unit n s) N Y (level_lattice_pair κ n ⟨j, h⟩) (coordinate_lattice_pair κ n x ⟨j, h⟩) else 0
  have hrj : ∀ i : Fin s, r i = lattice_pair_comparison p (summand_degree ι κ Unit n s) N Y (level_lattice_pair κ n i) (coordinate_lattice_pair κ n x i) :=
    fun i => by simp only [r, i.2, ↓reduceDIte]
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact lattice_pair_comparison_nonneg h1 _ _
    · exact le_rfl
  have h_loc_6240 : ∀ i : Fin s, lattice_pair_comparison p (summand_degree ι κ Unit n s) N Y (level_lattice_pair κ n i) (level_operator_lattice_pairs κ n) = 0 :=
    fun i => lattice_comparison_eq_zero_of_le h1 (dual_lattice_witt_eval hloc z ρ pl N i)
  have analytic_condition_12 : ∀ i j : Fin s, j ≤ i → lattice_pair_comparison p (summand_degree ι κ Unit n s) N Y (level_lattice_pair κ n i) (level_lattice_pair κ n j) = 0 :=
    fun i j h => lattice_comparison_eq_zero_of_le h1 (dual_lattice_witt_eval_mono hloc z ρ pl N h)
  have h_loc_22808 : ∀ i : Fin s, lattice_pair_comparison p (summand_degree ι κ Unit n s) N Y (level_lattice_pair κ n i) (map_111 κ n i) = 0 :=
    fun i => lattice_comparison_eq_zero_of_le h1 (bounded_degree_vanishing_relations hlo_136 hL hk hn pl hρ hp hN i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i →
      lattice_pair_comparison p (summand_degree ι κ Unit n s) N Y (level_lattice_pair κ n i) (iterated_lattice_inf κ n x j) ≤ ∑ j' ∈ Finset.range j, r j' := by
    intro i j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero]
      exact (h_loc_6240 i).le
    | succ j ih =>
      intro hj
      have hi := i.2
      have hjs : j < s := by omega
      have hji : (⟨j, hjs⟩ : Fin s) ≤ i := show j ≤ (i : ℕ) by omega
      rw [iterated_lattice_inf]
      simp only [hjs, ↓reduceDIte]
      rw [Finset.sum_range_succ]
      refine (lattice_pair_comparison_inf_le_add h1 _ _ _).trans ?_
      have h2' := lattice_pair_comparison_triangle (p := p) (dep := summand_degree ι κ Unit n s) (N := N) (y := Y) h1
          (level_lattice_pair κ n i)
        (level_lattice_pair κ n ⟨j, hjs⟩) (coordinate_lattice_pair κ n x ⟨j, hjs⟩)
      rw [analytic_condition_12 i ⟨j, hjs⟩ hji, zero_add, ← hrj] at h2'
      exact add_le_add (ih (by omega)) h2'
  have exists_square_parameter_configuration : ∀ i : Fin s, r i ≤ distinguished_coordinate_monomial k * ∑ j ∈ Finset.range i, r j + polynomial_height_factor k s := by
    intro i
    rw [hrj i]
    have hD : lattice_pair_comparison p (summand_degree ι κ Unit n s) N Y (level_lattice_pair κ n i) (iterated_lattice_inf κ n x i ⊓ map_111 κ n i ⊓ level_operator_lattice_pairs κ n) ≤
        ∑ j ∈ Finset.range i, r j := by
      refine (lattice_pair_comparison_inf_le_add h1 _ _ _).trans ?_
      rw [h_loc_6240 i, add_zero]
      refine (lattice_pair_comparison_inf_le_add h1 _ _ _).trans ?_
      rw [h_loc_22808 i, add_zero]
      exact hpre i i le_rfl
    have hD0 := lattice_pair_comparison_nonneg (p := p) (dep := summand_degree ι κ Unit n s) (N := N) (y := Y) h1 (level_lattice_pair κ n i)
      (iterated_lattice_inf κ n x i ⊓ map_111 κ n i ⊓ level_operator_lattice_pairs κ n)
    have h_loc_24386 := lattice_pair_comparison_nonneg (p := p) (dep := summand_degree ι κ Unit n s) (N := N) (y := Y) h1 (level_lattice_pair κ n i)
        (coordinate_lattice_pair κ n x i)
    have hmem : paired_coordinate_data κ n x i (iterated_lattice_inf κ n x i) ∈ (paired_variable_data ι κ Unit n s k x).rules :=
      List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
    have hsum : ((paired_coordinate_data κ n x i (iterated_lattice_inf κ n x i)).pl.map fun f =>
        dp (paired_coordinate_data κ n x i (iterated_lattice_inf κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
            dq i f * real_polynomial_complexity_bound k s (i + 1) (x.2.2.1 i f) := by
      simp only [paired_coordinate_data, List.map_map, Function.comp_def, h_loc_11556]
      exact sum_filtered_list_eq_finset_sum _ _
    have h_loc_17530 : ((∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * real_polynomial_complexity_bound k s (i + 1) (x.2.2.1 i f)) - degree_weight k s (i + 1) (lift_subspace_1 x i)) *
          lattice_pair_comparison p (summand_degree ι κ Unit n s) N Y (level_lattice_pair κ n i) (coordinate_lattice_pair κ n x i) ≤
        (∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
            dq i f * real_polynomial_complexity_bound k s (i + 1) (x.2.2.1 i f)) *
          lattice_pair_comparison p (summand_degree ι κ Unit n s) N Y (level_lattice_pair κ n i) (iterated_lattice_inf κ n x i ⊓ map_111 κ n i ⊓ level_operator_lattice_pairs κ n) + 1 /
              (Pol_100.sz k : ℝ) := by
      have h := uniform_complexity_add_bound (len := lattice_pair_comparison p (summand_degree ι κ Unit n s) N Y)
          (o := (.inl () : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k)))
        (dp := dp) (e := 1 / (Pol_100.sz k : ℝ))
        (D := lattice_pair_comparison p (summand_degree ι κ Unit n s) N Y (level_lattice_pair κ n i) (iterated_lattice_inf κ n x i ⊓ map_111 κ n i ⊓ level_operator_lattice_pairs κ n))
            (hR _ hmem)
        (fun f hf => by obtain ⟨pair_eq_code_of_equality, -, rfl⟩ := List.mem_map.1 hf; rfl)
        (fun f hf => by
          obtain ⟨pair_eq_code_of_equality, -, rfl⟩ := List.mem_map.1 hf
          exact lattice_comparison_eq_zero_of_le h1 (dual_lattice_atom_mono hloc
              (Finset.singleton_subset_iff.2 (inr_inr_inl_mem_level_indices i i pair_eq_code_of_equality))
            (fun l _ => rfl)))
      rw [hsum] at h
      exact h
    have h_loc_7884 := weight_difference_bound.2.2 i
    have hc : tot_100 k s 1 ≤ tot_100 k s (i + 1) := polynomial_weight_one_le hk (by omega)
    have hcpos : 0 < tot_100 k s (i + 1) := degree_coeff_bound_pos hk (by omega)
    set S0 := ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
        dq i f * real_polynomial_complexity_bound k s (i + 1) (x.2.2.1 i f)
    set X := lattice_pair_comparison p (summand_degree ι κ Unit n s) N Y (level_lattice_pair κ n i) (coordinate_lattice_pair κ n x i)
    set D := lattice_pair_comparison p (summand_degree ι κ Unit n s) N Y (level_lattice_pair κ n i) (iterated_lattice_inf κ n x i ⊓ map_111 κ n i ⊓ level_operator_lattice_pairs κ n)
    set WeightedIrreducibilityBounds := ∑ j ∈ Finset.range i, r j
    set c := tot_100 k s (i + 1)
    have h3 : c * assemble_modular_levels k * X ≤ c * (k : ℝ) ^ 2 / 3 * WeightedIrreducibilityBounds + 1 / (Pol_100.sz k : ℝ) := by
      have h4 : c * assemble_modular_levels k * X ≤ (S0 - degree_weight k s (i + 1) (lift_subspace_1 x i)) * X :=
        mul_le_mul_of_nonneg_right (by linarith [weight_difference_bound.2.1 i]) h_loc_24386
      have h5 : S0 * D ≤ c * (k : ℝ) ^ 2 / 3 * WeightedIrreducibilityBounds :=
          mul_le_mul h_loc_7884 hD hD0 (div_nonneg (mul_nonneg hcpos.le (sq_nonneg _)) (by norm_num))
      linarith
    have hce : 0 < c * assemble_modular_levels k := mul_pos hcpos he
    apply le_of_mul_le_mul_left ?_ hce
    have e1 : c * assemble_modular_levels k * (distinguished_coordinate_monomial k * WeightedIrreducibilityBounds + polynomial_height_factor k s) =
        c * (k : ℝ) ^ 2 / 3 * WeightedIrreducibilityBounds + c / ((Pol_100.sz k : ℝ) * tot_100 k s 1) := by
      have lie_bracket_eq_zero_of_ne : assemble_modular_levels k ≠ 0 := he.ne'
      have h_ne_zero_1003 : tot_100 k s 1 ≠ 0 := hc1.ne'
      have hR' : (Pol_100.sz k : ℝ) ≠ 0 := hlo_118.ne'
      unfold distinguished_coordinate_monomial polynomial_height_factor
      field_simp
    have e2 : 1 / (Pol_100.sz k : ℝ) ≤ c / ((Pol_100.sz k : ℝ) * tot_100 k s 1) := by
      rw [div_le_div_iff₀ hlo_118 (mul_pos hlo_118 hc1)]
      nlinarith
    rw [e1]
    linarith
  have h_loc_17783 : ∀ j, j ≤ s → ∑ j' ∈ Finset.range j, r j' + polynomial_height_factor k s ≤
      (distinguished_coordinate_monomial k + 2) ^ j * polynomial_height_factor k s := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjs : j < s := by omega
      have h' : r j ≤ distinguished_coordinate_monomial k * ∑ j' ∈ Finset.range j, r j' + polynomial_height_factor k s := exists_square_parameter_configuration ⟨j, hjs⟩
      have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr0 j
      have h4 := mul_le_mul_of_nonneg_left (ih (by omega))
          (by linarith : (0 : ℝ) ≤ distinguished_coordinate_monomial k + 2)
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [mul_nonneg hA hE]
  intro i
  have h5 := exists_square_parameter_configuration i
  have abv_100 := h_loc_17783 i (le_of_lt i.2)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
  have h7 := mul_le_mul_of_nonneg_left abv_100 (by linarith : (0 : ℝ) ≤ distinguished_coordinate_monomial k + 2)
  have h_loc_7462 : degree_weight_3 k s i / (Pol_100.sz k : ℝ) = (distinguished_coordinate_monomial k + 2) ^ ((i : ℕ) + 1) * polynomial_height_factor k s := by
    unfold degree_weight_3 distinguished_coordinate_monomial polynomial_height_factor
    rw [mul_one_div, div_div]
    ring
  rw [h_loc_7462, ← hrj i, pow_succ]
  nlinarith [mul_nonneg hA hE]

end w_arith.ConstantTuple_1.PolynomialCoordinates_4.Over
