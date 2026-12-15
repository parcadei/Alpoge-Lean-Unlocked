import P.PolynomialSizeBounds_M30886
import P.MemBinaryPadicWeightFiltrationOfLe_M36589
import P.CartierImageCondition_M76262

noncomputable section
namespace w_arith.FixedDegree_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V w_arith.exists_symplectic_action_with_shift.cartier_image_condition
open w_arith.V.is_adapted_family (specialize CompatiblePolynomialPresentation IndependentTriple pol_104)
open w_arith.V.EffectiveForm_1 (Bounded_1)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)
open Fintype (card)
open w_arith.AllDegreesForm_1
open w_arith.V.is_adapted_family.witt_discriminant_condition (integral_model_variable eval_witt_coordinate coordinate_weight_bound coordinate_mem_weight_filtration_1 mem_binary_padic_weight_filtration_of_le
  mem_weight_filtration_of_le_3)

variable {γ ι ζ φ μ κ : Type} [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ]

def witt_component_value (p : ℕ) (n : ℕ) {S : Type} [CommRing S] (w : WittVector p S) : S := w.coeff 0 ^ p ^ (n - 1)

private def indexed_branch_variable (j : μ) (f : φ) (b : Bool) :
    Option ζ → ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × pol_104 ζ φ)
  | none => .inl (.inr (j, .inl (f, if b then 1 else 0)))
  | some i => .inr (j, some (f, b, i))

omit [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] in
private theorem injective_index_encoding (j : μ) (f : φ) (b : Bool) :
    Function.Injective (indexed_branch_variable (ι := ι) (ζ := ζ) j f b) := by
  rintro (_ | a) (_ | c) h <;> simp_all [indexed_branch_variable]

private def auxiliary_analytic_coordinate (p : ℕ) [Fact p.Prime] (n : ℕ) (j : μ) (c : Fin 4) (b : Bool)
    (R' : φ → AnalyticCoordinateData (padic_matrix_set_transform p) n (Option ζ)) :
    AnalyticCoordinateData (padic_matrix_set_transform p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × pol_104 ζ φ) :=
  ∑ f, integral_model_variable p (padic_matrix_set_transform p) n (.inl (.inr (j, .inl (f, c)))) * pull p (padic_matrix_set_transform p) n (indexed_branch_variable j f b) (R' f)

theorem polynomial_jet_degree_estimate (relative_integrality_2 : local_taylor_congruence.mv_polynomial_degree_condition_3) (p : ℕ) [Fact p.Prime] (n k : ℕ) (hn : 0 < n) (j : μ)
    (R : φ → AnalyticCoordinateData (padic_matrix_set_transform p) n ζ) (hR : ∀ f, R f ∈ weight_filtration_1 p _ _ 1 k) (τ : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × pol_104 ζ φ → ℝ) (s s' : ℝ)
    (hτ : 0 ≤ s ∧ ∀ f, τ (.inl (.inr (j, .inl (f, 1)))) ≤ s ∧ τ (.inl (.inr (j, .inl (f, 2)))) ≤ s' ∧
      ∀ i, τ (.inr (j, some (f, true, i))) ≤ s) :
    ∃ P Q : AnalyticCoordinateData (padic_matrix_set_transform p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × pol_104 ζ φ),
      P ∈ weight_filtration_1 p _ _ τ (τ (.inl (.inr (j, .inr 1))) + s' + (n * k : ℕ) * s) ∧
      P ∈ weight_filtration_1 p _ _ 1 ((n * k + 2 : ℕ) : ℝ) ∧ Q ∈ weight_filtration_1 p _ _ 1 ((n * k + 2 : ℕ) : ℝ) ∧
      ∀ (S : Type) [CommRing S] [Algebra (padic_matrix_set_transform p) S] [CharP S p] (x : WittCoordinateLift p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × pol_104 ζ φ) S) (Z : φ → ζ → WittVector p S),
        (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) = x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
        ev (padic_matrix_set_transform p) _ x P = witt_component_value p n (x (.inl (.inr (j, .inr 1)))) * ∑ f, witt_component_value p n (x (.inl (.inr (j, .inl (f, 2))))) *
            witt_component_value p n (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) * ev (padic_matrix_set_transform p) _ (Z f) (R f) ∧
        ev (padic_matrix_set_transform p) _ x Q = ∑ f, witt_component_value p n (x (.inl (.inr (j, .inl (f, 3))))) *
            witt_component_value p n (x (.inl (.inr (j, .inl (f, 0))))) ^ (n * k) * ev (padic_matrix_set_transform p) _ (Z f) (R f) +
          witt_component_value p n (x (.inr (j, none))) * ∑ f, witt_component_value p n (x (.inl (.inr (j, .inl (f, 2))))) *
            witt_component_value p n (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) * ev (padic_matrix_set_transform p) _ (Z f) (R f) := by
  have hpf : polynomial_elimination_condition_8 p (padic_matrix_set_transform p) n := w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.cartier_image_condition_1 p (padic_matrix_set_transform p) n
  choose R' hR' using fun f => relative_integrality_2 p (padic_matrix_set_transform p) ζ n k (R f) hn (hR f)
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_loc_16053 : ∀ f b, pull p (padic_matrix_set_transform p) n (indexed_branch_variable (ι := ι) j f b) (R' f) ∈ weight_filtration_1 p _ _ 1 ((n * k : ℕ) : ℝ) :=
    fun f b => (hpf _ (injective_index_encoding j f b)).1 1 _ _ (by
      rw [Pi.one_comp]; exact Alg_101.mem_weight_filtration_of_mem_unit_submodule (hR' f).1)
  have h_loc_17797 : ∀ c b, auxiliary_analytic_coordinate (ι := ι) p n j c b R' ∈ weight_filtration_1 p _ _ 1 (1 + ((n * k : ℕ) : ℝ)) := fun c b =>
    Submodule.sum_mem _ fun f _ => mul_mem_weight_filtration_add_2 (coordinate_mem_weight_filtration_1 hn _) (h_loc_16053 f b)
  have h_loc_3702 : ∀ f, pull p (padic_matrix_set_transform p) n (indexed_branch_variable (ι := ι) j f true) (R' f) ∈
      weight_filtration_1 p _ _ τ (s * ((n * k : ℕ) : ℝ)) :=
    fun f => (hpf _ (injective_index_encoding j f true)).1 τ _ _ (mem_weight_filtration_of_le_3 (fun o => by
      cases o with
      | none => simpa [indexed_branch_variable] using (hτ.2 f).1
      | some i => exact (hτ.2 f).2.2 i) (hR' f).1)
  have com_102 : ∀ (S : Type) [CommRing S] [Algebra (padic_matrix_set_transform p) S] [CharP S p]
      (x : WittCoordinateLift p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × pol_104 ζ φ) S) (Z : φ → ζ → WittVector p S),
      (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) = x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
      ∀ f b, ev (padic_matrix_set_transform p) _ x (pull p (padic_matrix_set_transform p) n (indexed_branch_variable j f b) (R' f)) =
        witt_component_value p n (x (.inl (.inr (j, .inl (f, if b then 1 else 0))))) ^ (n * k) * ev (padic_matrix_set_transform p) _ (Z f) (R f) := by
    intro S _ _ _ x Z hx f b
    rw [(hpf _ (injective_index_encoding j f b)).2.2.1 S x]
    have he : x ∘ indexed_branch_variable j f b =
        fun o : Option ζ => o.elim 1 (Z f) * x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) := by
      funext o
      cases o with
      | none => simp [indexed_branch_variable]
      | some i => simp only [Function.comp_apply, indexed_branch_variable, Option.elim_some]; rw [hx, mul_comm]
    rw [he, (hR' f).2 S _ (Z f)]
    rfl
  have h_loc_12600 : ∀ (S : Type) [CommRing S] [Algebra (padic_matrix_set_transform p) S] [CharP S p]
      (x : WittCoordinateLift p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × pol_104 ζ φ) S) (Z : φ → ζ → WittVector p S),
      (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) = x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
      ∀ c b, ev (padic_matrix_set_transform p) _ x (auxiliary_analytic_coordinate p n j c b R') = ∑ f, witt_component_value p n (x (.inl (.inr (j, .inl (f, c))))) *
        witt_component_value p n (x (.inl (.inr (j, .inl (f, if b then 1 else 0))))) ^ (n * k) * ev (padic_matrix_set_transform p) _ (Z f) (R f) := by
    intro S _ _ _ x Z hx c b
    simp only [auxiliary_analytic_coordinate, map_sum, map_mul, eval_witt_coordinate hn, com_102 S x Z hx, mul_assoc]
    rfl
  refine ⟨integral_model_variable p (padic_matrix_set_transform p) n (.inl (.inr (j, .inr 1))) * auxiliary_analytic_coordinate p n j 2 true R',
    auxiliary_analytic_coordinate p n j 3 false R' + integral_model_variable p (padic_matrix_set_transform p) n (.inr (j, none)) * auxiliary_analytic_coordinate p n j 2 true R', ?_, ?_, ?_, ?_⟩
  · refine mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (coordinate_weight_bound hn τ _) (Submodule.sum_mem _ fun f _ =>
      mul_mem_weight_filtration_add_2 (mem_binary_padic_weight_filtration_of_le (coordinate_weight_bound hn τ _) (hτ.2 f).2.1) (h_loc_3702 f))) (le_of_eq ?_)
    ring
  · exact mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (coordinate_mem_weight_filtration_1 hn _) (h_loc_17797 2 true)) (by push_cast; linarith)
  · exact add_mem (mem_binary_padic_weight_filtration_of_le (h_loc_17797 3 false) (by push_cast; linarith))
      (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (coordinate_mem_weight_filtration_1 hn _) (h_loc_17797 2 true)) (by push_cast; linarith))
  · intro S _ _ _ x Z hx
    have h1 := h_loc_12600 S x Z hx 2 true
    have h0 := h_loc_12600 S x Z hx 3 false
    simp only [↓reduceIte, Bool.false_eq_true] at h1 h0
    refine ⟨?_, ?_⟩
    · rw [map_mul, eval_witt_coordinate hn, h1]
      rfl
    · rw [map_add, map_mul, eval_witt_coordinate hn, h1, h0]
      rfl

end w_arith.FixedDegree_1
