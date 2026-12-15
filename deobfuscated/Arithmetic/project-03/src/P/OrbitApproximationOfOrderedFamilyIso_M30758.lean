import P.WittCoordinateLift_M77920
import P.PairedFrameBoundOfDet_M92506
import P.PrimeQuotientSubstitutionRelations_M39144

open int_106 PairedCoreHypotheses ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Module
noncomputable section
namespace finite_place_sum.ControlledFiberMap

variable {K M : Equ_100} {A B C : Abe_100 K} {e : Alg_100 →+* ℂ} {ε : ℚ → Alg_100} {g : ℕ} {π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A}
variable {l : ℕ}

theorem orbit_approximation_of_ordered_family_iso {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι]
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ} {φ : ι → auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type n'} {N : ℕ} (h : OrderedFamilyIso Ω Ω' φ N)
    (h_mem_2487 : Adj_101 Ω) (h_loc_12475 : Adj_101 Ω') : ∃ T : ι → V n → V n', (∀ i a, T i (chain_of_injective_reindexing a) = chain_of_injective_reindexing (φ i a)) ∧
      ∀ F, DifferentiablePointGerm Ω' 1 F → DifferentiablePointGerm Ω 1 (fun a => ∏ i, F (T i a)) ∧ ∀ w, (∀ i, trdeg_of_independent_coordinate_polynomials 1 (chain_of_injective_reindexing (φ i w)) F = F) →
        trdeg_of_independent_coordinate_polynomials 1 (chain_of_injective_reindexing w) (fun a => ∏ i, F (T i a)) = fun a => ∏ i, F (T i a) := by
  choose T hT using fun i => exists_continuous_linear_extension (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, sym (T i x) (T i y) = sym x y := fun x y => dense_range_reindexing.induction_on₂
    (p := fun x y => ∑ i, sym (T i x) (T i y) = sym x y)
    (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => by
      simp only [hT, substitution_reindex]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨DifferentiablePointGerm.witt_filtration_finset_prod h_mem_2487 (l := fun _ => 1) (fun _ => h_loc_12475)
    (fun _ => hu) (fun i => (T i).toLinearMap) A (fun i x => dense_range_reindexing.induction_on
      (p := fun x => eve_101 Ω' (T i x) = A i *ᵥ eve_101 Ω x) x
      (isClosed_eq (by unfold ComplexArithmetic.K.eve_101 complex_of_rooted_direction_system; fun_prop) (by unfold ComplexArithmetic.K.eve_101 complex_of_rooted_direction_system; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun w hw => funext fun x => ?_⟩⟩
  rw [ComplexArithmetic.K.trdeg_of_independent_coordinate_polynomials, ← s, Complex.ofReal_sum, Finset.mul_sum,
    show ∀ f : ι → ℂ, ex (∑ i, f i) = ∏ i, ex (f i) from fun f => by
      rw [ex, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT]
  exact congrFun (hw i) _

end finite_place_sum.ControlledFiberMap

end
