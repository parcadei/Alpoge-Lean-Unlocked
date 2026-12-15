import P.CyclotomicSizeBound_M91782
import P.SymmetricMinorInl_M08303

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex w_arith.AbelianHeights_1 ArithmeticAnalysis

open private quadratic_exponent nat_abs_le_monomial_degree theta_phase_factorization from P.SymmetricMinorInl_M08303

variable {g M : ℕ} {O : Subring ℂ}

private theorem laurent_series_group_by_exponent {σ Λ : Type} [Fintype σ] {H : Set (σ → ℂ)} {c : Λ → ℂ} {n : Λ → σ →₀ ℕ}
    (hc : ∀ l, c l ∈ O) (hn : ∀ d, ∃ s : Finset Λ, ∀ l, n l = d → l ∈ s)
    (hs : ∀ ξ ∈ H, Summable fun l => c l * prod_units_zpow (n l) ξ) :
    (fun ξ => ∑' l, c l * prod_units_zpow (n l) ξ) ∈ analytic_function_subring_1 O H := by
  choose s hmem using hn
  have hi : ∀ d, Function.Injective fun x : {l // n l = d} => (⟨x.1, hmem d x.1 x.2⟩ : s d) :=
    fun d x y h => Subtype.ext (congrArg (fun z : s d => z.1) h)
  have : ∀ d, Fintype {l // n l = d} := fun d => @Fintype.ofFinite _ (Finite.of_injective _ (hi d))
  refine ⟨fun d => ∑ x : {l // n l = d}, c x, fun d => sum_mem fun x _ => hc x.1, fun ξ hξ => ?_⟩
  refine ((Equiv.sigmaFiberEquiv n).hasSum_iff.2 (hs ξ hξ).hasSum).sigma fun d => ?_
  convert hasSum_fintype _ using 1
  change (∑ x : {l // n l = d}, c x) * _ = _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by simp [x.2]

private theorem phase_pow_eq_one (b : FiniteRelationWitnesses (Fin g) M) (l : Fin g → ℤ) :
    ex ((fun i => 2 * (l i : ℂ) + (field_range_le_of_ratios_generate b).1 i) ⬝ᵥ complex_of_rooted_direction_system (field_range_le_of_ratios_generate b).2) ^ (4 * M ^ 2) = 1 := by
  rw [ex, dotProduct, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
  rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I (2 * ((2 * l i * M + (b.1 i : ℕ)) * (b.2 i : ℕ)))]
  congr 1
  simp only [field_range_le_of_ratios_generate, complex_of_rooted_direction_system]
  push_cast
  field_simp
  ring

variable (hO : ∀ z : ℂ, z ^ (4 * M ^ 2) = 1 → z ∈ O)

include hO

private theorem theta_summand_factorization (e : Bool) (b : FiniteRelationWitnesses (Fin g) M) (t : genus_indexed_polynomial_family g) {c : ℂ}
    (hw : ∀ x : Fin g → ℂ, (∀ i, M * x i ∈ O) → c * quadratic_feature_vector e x t ∈ O) :
    (fun ξ => (if e then prod_units_zpow (symmetric_exponent_vector g M) ξ else 1) *
        (c * theta_summand_1 e (symmetric_coordinate_matrix M ξ).1 (if e then (symmetric_coordinate_matrix M ξ).2 else 0) (field_range_le_of_ratios_generate b) t)) ∈
      analytic_function_subring_1 O {ξ | Adj_101 (symmetric_coordinate_matrix M ξ).1} := by
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  have wed_100 : ∀ l i, (M : ℂ) * exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l i = v l i := fun l i => by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp only [exists_uniform_model_threshold, field_range_le_of_ratios_generate, v]
    push_cast
    field_simp
  have h_loc_5629 : ∀ ξ l, c * quadratic_feature_vector e (exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l) t *
      ex ((fun i => 2 * (l i : ℂ) + (field_range_le_of_ratios_generate b).1 i) ⬝ᵥ complex_of_rooted_direction_system (field_range_le_of_ratios_generate b).2) *
        prod_units_zpow (quadratic_exponent (if e then M else 0) (v l)) ξ =
      (if e then prod_units_zpow (symmetric_exponent_vector g M) ξ else 1) * (c * (quadratic_feature_vector e (exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l) t *
        (ex (2 * (exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l ⬝ᵥ if e then (symmetric_coordinate_matrix M ξ).2 else 0)) *
          term (symmetric_coordinate_matrix M ξ).1 (field_range_le_of_ratios_generate b) l))) := fun ξ l => by
    rw [mul_assoc, ← theta_phase_factorization e b (wed_100 l)]
    ring
  simp only [theta_summand_1, ← tsum_mul_left, ← h_loc_5629]
  refine laurent_series_group_by_exponent (fun l => ?_) (fun d => ?_) fun ξ hξ => ?_
  · exact mul_mem (hw _ fun i => wed_100 l i ▸ intCast_mem O _) (hO _ (phase_pow_eq_one b l))
  · obtain ⟨s, -, hl⟩ := exists_finset_lattice_box b d.degree
    exact ⟨s, fun l e => hl l fun i => e ▸ nat_abs_le_monomial_degree _ (v l) i⟩
  · simp only [h_loc_5629]
    exact ((norm_theta_term_formula hξ.2 e _ (field_range_le_of_ratios_generate b) t).of_norm.mul_left _).mul_left _

private theorem TwoSidedPhaseData.rank_minor_factorization (s : TwoSidedPhaseData g M) (r : theta_coordinate_index g M) (t : genus_indexed_polynomial_family g) {c : ℂ}
    (hw : ∀ x : Fin g → ℂ, (∀ i, M * x i ∈ O) → c * quadratic_feature_vector r.isRight x t ∈ O) :
    (fun ξ => (if r.isRight then prod_units_zpow (symmetric_exponent_vector g M) ξ else 1) * (c * s.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) r t)) ∈
      analytic_function_subring_1 O {ξ | Adj_101 (symmetric_coordinate_matrix M ξ).1} := by
  have h (b : FiniteRelationWitnesses (Fin g) M) : s.phase r * complex_relation_coefficient b ∈ O := mul_mem (hO _ (s.phase_pow_eq_one r))
    (hO _ (by rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, relation_factor_pow_eq_one, one_pow]))
  cases r with
  | inl b =>
    refine ana_104 (mul_mem (con_108 (h (s.left b)))
      (theta_summand_factorization hO false (s.left b) t hw)) fun ξ hξ => ?_
    simp only [exists_complementary_rank_minor, Sum.map_inl, theta_relation_eq_smul hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inl, Bool.false_eq_true,
      ite_false, Pi.mul_apply]
    ring
  | inr b =>
    refine ana_104 (mul_mem (con_108 (h (s.right b)))
      (theta_summand_factorization hO true (s.right b) t hw)) fun ξ hξ => ?_
    simp only [exists_complementary_rank_minor, Sum.map_inr, orbit_term_inr hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inr, ite_true,
      Pi.mul_apply]
    ring

theorem TwoSidedPhaseData.weighted_phase_mem (s : TwoSidedPhaseData g M) (r : theta_coordinate_index g M) (e : Bool) :
    (fun ξ => (if r.isRight then prod_units_zpow (symmetric_exponent_vector g M) ξ else 1) *
      s.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) r (.inl (.inl e))) ∈ analytic_function_subring_1 O {ξ | Adj_101 (symmetric_coordinate_matrix M ξ).1} := by
  have key := s.rank_minor_factorization hO r (.inl (.inl e)) (c := 1) fun _ _ => by
    simp only [quadratic_feature_vector, one_mul]
    split_ifs
    exacts [one_mem _, zero_mem _]
  simpa only [one_mul] using key

private theorem TwoSidedPhaseData.matrix_entries_mem_graded_piece (s : TwoSidedPhaseData g M) (r : theta_coordinate_index g M) (t : genus_indexed_polynomial_family g) :
    (fun ξ => (if r.isRight then prod_units_zpow (symmetric_exponent_vector g M) ξ else 1) *
      (M ^ 2 * s.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) r t)) ∈ analytic_function_subring_1 O {ξ | Adj_101 (symmetric_coordinate_matrix M ξ).1} := by
  refine s.rank_minor_factorization hO r t fun x h => ?_
  rcases t with (e | j) | q <;> simp only [quadratic_feature_vector]
  · refine mul_mem (pow_mem (natCast_mem O M) 2) ?_
    split_ifs
    exacts [one_mem _, zero_mem _]
  · split_ifs
    · rw [sq, mul_assoc]
      exact mul_mem (natCast_mem O M) (h j)
    · exact mul_mem (pow_mem (natCast_mem O M) 2) (zero_mem _)
  · rw [sq, mul_mul_mul_comm]
    exact mul_mem (h _) (h _)

theorem TwoSidedPhaseData.two_sided_phase_product_identity (s : TwoSidedPhaseData g M) {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → theta_coordinate_index g M) (u : ι → genus_indexed_polynomial_family g) :
    (fun ξ => prod_units_zpow (symmetric_exponent_vector g M) ξ ^ (4 * (Finset.univ.filter fun i => (f i).isRight).card) *
      ((M ^ (8 * Fintype.card ι) : ℕ) * (of fun i j => s.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) (f i) (u j)).det ^ 4)) ∈
        analytic_function_subring_1 O {ξ | Adj_101 (symmetric_coordinate_matrix M ξ).1} := by
  have dif_105 : (fun ξ => (of fun i j => (if (f i).isRight then prod_units_zpow (symmetric_exponent_vector g M) ξ else 1) *
      (M ^ 2 * s.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) (f i) (u j))).det) ∈ analytic_function_subring_1 O {ξ | Adj_101 (symmetric_coordinate_matrix M ξ).1} :=
    ana_104 (sum_mem (t := Finset.univ) fun (p : Equiv.Perm ι) _ => mul_mem
      (con_108 (intCast_mem O (Equiv.Perm.sign p)))
      (prod_mem (t := Finset.univ) fun i _ => s.matrix_entries_mem_graded_piece hO (f (p i)) (u i))) fun ξ _ => by
        simp only [det_apply', Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, of_apply]
  refine ana_104 (pow_mem dif_105 4) fun ξ _ => ?_
  have e : (of fun i j => (M : ℂ) ^ 2 * s.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) (f i) (u j)) =
      (M : ℂ) ^ 2 • of fun i j => s.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) (f i) (u j) := rfl
  refine (congrArg (· ^ 4) (det_mul_column _ (of fun i j => (M : ℂ) ^ 2 * s.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) (f i) (u j)))).trans ?_
  rw [e, det_smul, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const]
  push_cast
  ring

end NumberFieldEmbeddings_1
