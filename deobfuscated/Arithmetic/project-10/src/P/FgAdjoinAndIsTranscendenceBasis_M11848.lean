module
public import P.VanishingOfOppositeLinearForms_M23309

@[expose] public section

noncomputable section
namespace w_arith.translated_modular_norm
open MvPolynomial NumberField
open Ari_102.Pri_101.PrimeSupport_2 (ex exp_div_mem_ball)

section Poly
variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}

def SymplecticLieConditions (f : MvPolynomial σ ℤ) (n : ℕ) : Prop := (∃ s, f = monomial s 1) ∧ f.totalDegree ≤ n
def has_normalized_inverse_data (f : MvPolynomial σ ℤ) (n : ℕ) (c : ℤ) : Prop := f.totalDegree ≤ n ∧ ∀ a, |f.coeff a| ≤ c

theorem symplectic_lie_conditions_variable (x : σ) : SymplecticLieConditions (X x : MvPolynomial σ ℤ) 1 := ⟨⟨_, rfl⟩, by simp⟩
theorem symplectic_lie_one : SymplecticLieConditions (1 : MvPolynomial σ ℤ) 0 := ⟨⟨0, by simp⟩, by simp⟩
theorem SymplecticLieConditions.mono (hf : SymplecticLieConditions f n) (h : n ≤ n') : SymplecticLieConditions f n' := ⟨hf.1, hf.2.trans h⟩
theorem SymplecticLieConditions.mul (hf : SymplecticLieConditions f n) (hg : SymplecticLieConditions g n') : SymplecticLieConditions (f * g) (n + n') := by
  refine ⟨?_, (totalDegree_mul _ _).trans (add_le_add hf.2 hg.2)⟩
  obtain ⟨s, rfl⟩ := hf.1
  obtain ⟨s', rfl⟩ := hg.1
  exact ⟨s + s', by rw [MvPolynomial.monomial_mul_monomial, one_mul]⟩
theorem SymplecticLieConditions.pow (hf : SymplecticLieConditions f n) (e : ℕ) : SymplecticLieConditions (f ^ e) (e * n) := by
  induction e with
  | zero => rw [pow_zero, zero_mul]; exact symplectic_lie_one
  | succ e ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hf
theorem symplectic_lie_conditions_prod {ι : Type} (t : Finset ι) {F : ι → MvPolynomial σ ℤ} (h : ∀ i ∈ t, SymplecticLieConditions (F i) n) :
    SymplecticLieConditions (∏ i ∈ t, F i) (t.card * n) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, zero_mul]; exact symplectic_lie_one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem SymplecticLieConditions.norm_sq_mul_pow_le_sum_of_squares (hf : SymplecticLieConditions f n) (h : n ≤ n') : has_normalized_inverse_data f n' 1 := by
  classical
  refine ⟨hf.2.trans h, fun a => ?_⟩
  obtain ⟨s, rfl⟩ := hf.1
  rw [coeff_monomial]
  split_ifs <;> simp
theorem has_normalized_inverse_data.fg_adjoin_and_is_transcendence_basis (hf : has_normalized_inverse_data f n c) (hg : has_normalized_inverse_data g n c') : has_normalized_inverse_data (f - g) n (c + c') := by
  refine ⟨(totalDegree_sub _ _).trans (max_le hf.1 hg.1), fun a => ?_⟩
  rw [MvPolynomial.coeff_sub]
  exact (abs_sub _ _).trans (add_le_add (hf.2 a) (hg.2 a))
theorem has_normalized_inverse_data.mono (hf : has_normalized_inverse_data f n c) (h : c ≤ c') : has_normalized_inverse_data f n c' := ⟨hf.1, fun a => (hf.2 a).trans h⟩
end Poly

theorem symplectic_lie_bound_single {r : ℕ} (hr : 1 ≤ r) (v : Fin 3) : SymplecticLieConditions (exists_uniform_valuation_bound_of_is_algebraic r v) ((r ^ 2 + 1) * r ^ 2) := by
  have := symplectic_lie_conditions_prod (n := r ^ 2) Finset.univ (F := fun j => (X (IntegralLieBracketBasis.u v j) : MvPolynomial (IntegralLieBracketBasis r) ℤ) ^ ex r j)
    fun j _ => ((symplectic_lie_conditions_variable _).pow _).mono (by rw [mul_one]; exact (exp_div_mem_ball hr j).2)
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem symplectic_lie_bound_triple {r : ℕ} (hr : 1 ≤ r) : SymplecticLieConditions (local_exponent_sum_sub_correction r) (3 * ((r ^ 2 + 1) * r ^ 2)) := by
  have := symplectic_lie_conditions_prod (n := (r ^ 2 + 1) * r ^ 2) Finset.univ
    (F := fun v : Fin 3 => ∏ j, (X (IntegralLieBracketBasis.u v j) : MvPolynomial (IntegralLieBracketBasis r) ℤ) ^ (ex r j - 1)) fun v _ => by
      have := symplectic_lie_conditions_prod (n := r ^ 2) Finset.univ
        (F := fun j => (X (IntegralLieBracketBasis.u v j) : MvPolynomial (IntegralLieBracketBasis r) ℤ) ^ (ex r j - 1))
        fun j _ => ((symplectic_lie_conditions_variable _).pow _).mono (by rw [mul_one]; exact (Nat.sub_le _ _).trans (exp_div_mem_ball hr j).2)
      rwa [Finset.card_univ, Fintype.card_fin] at this
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem normalized_inverse_rel {r : ℕ} (hr : 2 ≤ r) (i : Fin 7) : has_normalized_inverse_data (rel r i) (6 * r ^ 4) 3 := by
  have hr1 : 1 ≤ r := by omega
  have h2 : 2 * r ≤ r ^ 2 := by nlinarith
  have h4 : 4 * r ^ 2 ≤ r ^ 4 := by nlinarith
  have hP : (r ^ 2 + 1) * r ^ 2 = r ^ 4 + r ^ 2 := by ring
  have exists_uniform_valuation_bound_of_is_algebraic := fun v => hP ▸ symplectic_lie_bound_single hr1 v
  have adjoin_image_eq_top_of_base_change := hP ▸ symplectic_lie_bound_triple hr1
  have x := fun y : IntegralLieBracketBasis r => symplectic_lie_conditions_variable y
  have filtration_height_data := fun y : IntegralLieBracketBasis r => (x y).norm_sq_mul_pow_le_sum_of_squares (n' := 6 * r ^ 4) (by omega)
  fin_cases i
  · have := ((filtration_height_data IntegralLieBracketBasis.exists_polynomial_circuit_coefficients).fg_adjoin_and_is_transcendence_basis (((exists_uniform_valuation_bound_of_is_algebraic 0).mul ((exists_uniform_valuation_bound_of_is_algebraic 2).mul (x (IntegralLieBracketBasis.q 1)))).norm_sq_mul_pow_le_sum_of_squares (by omega))).fg_adjoin_and_is_transcendence_basis
      (((exists_uniform_valuation_bound_of_is_algebraic 0).mul ((((x IntegralLieBracketBasis.loc_100).pow r).mul (exists_uniform_valuation_bound_of_is_algebraic 1)).mul (x (IntegralLieBracketBasis.q 2)))).norm_sq_mul_pow_le_sum_of_squares (by omega))
    convert this.mono (c' := 3) (by norm_num) using 1
    simp only [rel, Fin.zero_eta, Matrix.cons_val_zero]
    ring
  · have := (filtration_height_data IntegralLieBracketBasis.exi_122).fg_adjoin_and_is_transcendence_basis ((((exists_uniform_valuation_bound_of_is_algebraic 1).mul ((exists_uniform_valuation_bound_of_is_algebraic 2).mul (x (IntegralLieBracketBasis.q 0)))).norm_sq_mul_pow_le_sum_of_squares (n' := 6 * r ^ 4) (by omega)).fg_adjoin_and_is_transcendence_basis
      (((exists_uniform_valuation_bound_of_is_algebraic 1).mul ((((x IntegralLieBracketBasis.exists_bounded_projective_scaling).pow r).mul (exists_uniform_valuation_bound_of_is_algebraic 0)).mul (x (IntegralLieBracketBasis.q 2)))).norm_sq_mul_pow_le_sum_of_squares (by omega)))
    convert this.mono (c' := 3) (by norm_num) using 1
    simp only [rel, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  · exact ((filtration_height_data IntegralLieBracketBasis.a).fg_adjoin_and_is_transcendence_basis ((((x IntegralLieBracketBasis.exists_bounded_projective_scaling).pow r).mul (x IntegralLieBracketBasis.exists_polynomial_circuit_coefficients)).norm_sq_mul_pow_le_sum_of_squares (by omega))).mono (by norm_num)
  · exact ((filtration_height_data IntegralLieBracketBasis.b).fg_adjoin_and_is_transcendence_basis ((((x IntegralLieBracketBasis.loc_100).pow r).mul (x IntegralLieBracketBasis.exi_122)).norm_sq_mul_pow_le_sum_of_squares (by omega))).mono (by norm_num)
  · have := ((filtration_height_data IntegralLieBracketBasis.c).fg_adjoin_and_is_transcendence_basis (filtration_height_data IntegralLieBracketBasis.a)).fg_adjoin_and_is_transcendence_basis (filtration_height_data IntegralLieBracketBasis.b)
    rw [sub_sub] at this
    exact this
  · have := ((filtration_height_data IntegralLieBracketBasis.m).fg_adjoin_and_is_transcendence_basis (((x IntegralLieBracketBasis.s).mul (x IntegralLieBracketBasis.b)).norm_sq_mul_pow_le_sum_of_squares (by omega))).fg_adjoin_and_is_transcendence_basis (((x IntegralLieBracketBasis.t).mul (x IntegralLieBracketBasis.a)).norm_sq_mul_pow_le_sum_of_squares (by omega))
    rw [sub_sub] at this
    exact this
  · exact ((filtration_height_data IntegralLieBracketBasis.exists_bounded_degree_map).fg_adjoin_and_is_transcendence_basis (adjoin_image_eq_top_of_base_change.norm_sq_mul_pow_le_sum_of_squares (by omega))).mono (by norm_num)

section Field
variable {F : Type} [Field F] [NumberField F]

theorem integer_invariant_nonneg (x : 𝓞 F) : 0 ≤ lie_hom_of_commutator x := Real.log_nonneg (le_max_left _ _)
theorem arithmetic_product_nonneg (x : ℤ) : 0 ≤ derivation_finset_prod x := Real.log_nonneg (le_max_left _ _)
theorem one_le_number_field_log_bound_1 (F : Type) [Field F] [NumberField F] : 1 ≤ number_field_log_bound F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold number_field_log_bound
  linarith

theorem integer_height_mul_le (x y : ℤ) : derivation_finset_prod (x * y) ≤ derivation_finset_prod x + derivation_finset_prod y := by
  unfold derivation_finset_prod
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem abs_norm_le_house_pow (x : 𝓞 F) : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, h2, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

theorem norm_height_le_finrank_mul (x : 𝓞 F) : derivation_finset_prod (Algebra.norm ℤ x) ≤ Module.finrank ℚ F * lie_hom_of_commutator x := by
  unfold derivation_finset_prod lie_hom_of_commutator
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (le_max_left _ _)) ((abs_norm_le_house_pow x).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _

theorem height_eq_embedding_sum_sub_log_norm {c : ℤ} (hc : |c| ≤ 3) : lie_hom_of_commutator (c : 𝓞 F) ≤ 2 := by
  have h1 : house (((c : 𝓞 F)) : F) ≤ 3 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun φ => ?_
    have : (canonicalEmbedding F (((c : 𝓞 F)) : F)) φ = (c : ℂ) := by simp
    rw [this, Complex.norm_intCast]
    exact_mod_cast hc
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < max 1 (house (((c : 𝓞 F)) : F)) by positivity)
  have h3 : max 1 (house (((c : 𝓞 F)) : F)) ≤ 3 := max_le (by norm_num) h1
  unfold lie_hom_of_commutator
  linarith
end Field

end w_arith.translated_modular_norm
