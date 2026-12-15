module
public import P.GraphIdeal_M50687

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.CoreHypotheses
open MvPolynomial

namespace polynomial_krull_dimension_condition

variable {m k : ℕ}

def substitute_final_variables (P : Fin k → MvPolynomial (Fin m) ℚ) :
    MvPolynomial (Fin (m + k)) ℚ →ₐ[ℚ] MvPolynomial (Fin m) ℚ :=
  aeval (Fin.append X P)

theorem substitute_rename_cast_add (P : Fin k → MvPolynomial (Fin m) ℚ) (f : MvPolynomial (Fin m) ℚ) :
    substitute_final_variables P (rename (Fin.castAdd k) f) = f := by
  simp [substitute_final_variables, aeval_rename, Function.comp_def, Fin.append_left, aeval_X_left_apply]

theorem substitution_surjective (P : Fin k → MvPolynomial (Fin m) ℚ) :
    Function.Surjective (substitute_final_variables P) :=
  fun f => ⟨rename (Fin.castAdd k) f, substitute_rename_cast_add P f⟩

theorem substitution_difference_mem_relation_ideal (P : Fin k → MvPolynomial (Fin m) ℚ) (f : MvPolynomial (Fin (m + k)) ℚ) :
    f - rename (Fin.castAdd k) (substitute_final_variables P f) ∈
      Ideal.span (Set.range fun i => X (Fin.natAdd m i) - rename (Fin.castAdd k) (P i)) := by
  set J := Ideal.span (Set.range fun i => X (Fin.natAdd m i) - rename (Fin.castAdd k) (P i))
  have h : (Ideal.Quotient.mkₐ ℚ J).comp ((rename (Fin.castAdd k)).comp (substitute_final_variables P)) =
      Ideal.Quotient.mkₐ ℚ J := by
    apply MvPolynomial.algHom_ext
    intro j
    refine Fin.addCases (fun j => ?_) (fun i => ?_) j
    · simp [substitute_final_variables, Fin.append_left]
    · simp only [AlgHom.comp_apply, substitute_final_variables, aeval_X, Fin.append_right, Ideal.Quotient.mkₐ_eq_mk]
      symm
      rw [Ideal.Quotient.eq]
      exact Ideal.subset_span ⟨i, rfl⟩
  have := congrArg (fun φ => φ f) h
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
  have := Ideal.Quotient.eq.mp this.symm
  exact this

theorem graph_ideal_eq_comap (I : Ideal (MvPolynomial (Fin m) ℚ)) (P : Fin k → MvPolynomial (Fin m) ℚ) :
    graph_ideal I P = I.comap (substitute_final_variables P) := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro f hf
      simpa [Ideal.mem_comap, substitute_rename_cast_add] using hf
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp [substitute_final_variables, aeval_rename, Function.comp_def, Fin.append_left, Fin.append_right, aeval_X_left_apply]
  · intro f hf
    have hsplit : f = (f - rename (Fin.castAdd k) (substitute_final_variables P f)) + rename (Fin.castAdd k) (substitute_final_variables P f) := by
      ring
    rw [hsplit]
    exact Ideal.add_mem _ (Ideal.mem_sup_right (substitution_difference_mem_relation_ideal P f))
      (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf))

def graph_quotient_equiv (I : Ideal (MvPolynomial (Fin m) ℚ)) (P : Fin k → MvPolynomial (Fin m) ℚ) :
    (MvPolynomial (Fin (m + k)) ℚ ⧸ graph_ideal I P) ≃+* (MvPolynomial (Fin m) ℚ ⧸ I) :=
  (Ideal.quotEquivOfEq (by
    rw [← RingHom.comap_ker, Ideal.mk_ker, graph_ideal_eq_comap]; rfl :
      graph_ideal I P = RingHom.ker ((Ideal.Quotient.mk I).comp
        (substitute_final_variables P : MvPolynomial (Fin (m + k)) ℚ →+* MvPolynomial (Fin m) ℚ)))).trans
    (RingHom.quotientKerEquivOfSurjective
      (Ideal.Quotient.mk_surjective.comp (substitution_surjective P)))

end polynomial_krull_dimension_condition

open polynomial_krull_dimension_condition in
theorem polynomial_krull_dimension_condition_1 : polynomial_krull_dimension_condition := by
  intro m k I P
  refine ⟨?_, ringKrullDim_eq_of_ringEquiv (graph_quotient_equiv I P)⟩
  rw [graph_ideal_eq_comap]
  constructor
  · intro h
    have hs : Function.Surjective
        (substitute_final_variables P : MvPolynomial (Fin (m + k)) ℚ →+* MvPolynomial (Fin m) ℚ) := substitution_surjective P
    have hk : RingHom.ker (substitute_final_variables P : MvPolynomial (Fin (m + k)) ℚ →+* MvPolynomial (Fin m) ℚ) ≤
        I.comap (substitute_final_variables P) := fun x hx => by
      have hx' : substitute_final_variables P x = 0 := hx
      simp [Ideal.mem_comap, hx']
    have := Ideal.map_isPrime_of_surjective hs hk
    have e : Ideal.map (substitute_final_variables P : MvPolynomial (Fin (m + k)) ℚ →+* MvPolynomial (Fin m) ℚ)
        (I.comap (substitute_final_variables P)) = I := Ideal.map_comap_of_surjective _ hs I
    rwa [e] at this
  · intro h
    exact Ideal.comap_isPrime (substitute_final_variables P) I

end w_arith.PolynomialMeasure_10.CoreHypotheses
