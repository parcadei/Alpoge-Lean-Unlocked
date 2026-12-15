module

public import P.NumberFieldCoordinateConditions_M89084

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.RationalValues_1
open Polynomial

namespace SeparatingFormFamily

theorem binary_polynomial_hom_ext {S : Type*} [Semiring S] {g h : BinaryPolynomial_1 →+* S} (h₁ : g (C X) = h (C X))
    (h₂ : g X = h X) : g = h := by
  refine Polynomial.ringHom_ext (fun c => ?_) h₂
  have : g.comp C = h.comp C :=
    Polynomial.ringHom_ext (fun q => RingHom.congr_fun (Subsingleton.elim
      ((g.comp C).comp C) ((h.comp C).comp C)) q) h₁
  exact RingHom.congr_fun this c

section Dual

variable (g : E[X])

abbrev square_zero_projection : TrivSqZeroExt (AdjoinRoot g) (AdjoinRoot g) →+* AdjoinRoot g :=
  (TrivSqZeroExt.fstHom (AdjoinRoot g) (AdjoinRoot g) (AdjoinRoot g)).toRingHom

def binary_polynomial_jet_map (α β : AdjoinRoot g) : BinaryPolynomial_1 →+* TrivSqZeroExt (AdjoinRoot g) (AdjoinRoot g) :=
  eval₂RingHom (eval₂RingHom ((TrivSqZeroExt.inlHom _ _).comp
      ((AdjoinRoot.of g).comp ((algebraMap BinaryPolynomial_1 E).comp (algebraMap ℚ BinaryPolynomial_1))))
    (TrivSqZeroExt.inl (AdjoinRoot.of g (ι (C X))) + TrivSqZeroExt.inr α))
    (TrivSqZeroExt.inl (AdjoinRoot.of g (ι X)) + TrivSqZeroExt.inr β)

theorem binary_polynomial_lift_fst (α β : AdjoinRoot g) (m : BinaryPolynomial_1) :
    (binary_polynomial_jet_map g α β m).fst = AdjoinRoot.of g (ι m) := by
  have : (square_zero_projection g).comp (binary_polynomial_jet_map g α β) = (AdjoinRoot.of g).comp (algebraMap BinaryPolynomial_1 E) :=
    binary_polynomial_hom_ext (by simp [binary_polynomial_jet_map, ι]) (by simp [binary_polynomial_jet_map, ι])
  exact RingHom.congr_fun this m

variable [Fact (Irreducible g)]

theorem is_unit_image_nonzero_divisor (α β : AdjoinRoot g) (m : nonZeroDivisors BinaryPolynomial_1) :
    IsUnit (binary_polynomial_jet_map g α β m) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, binary_polynomial_lift_fst, isUnit_iff_ne_zero]
  exact (map_ne_zero_iff _ (AdjoinRoot.of g).injective).2
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors m.2)

def square_zero_root_hom (α β : AdjoinRoot g) : E →+* TrivSqZeroExt (AdjoinRoot g) (AdjoinRoot g) :=
  IsLocalization.lift (M := nonZeroDivisors BinaryPolynomial_1) (is_unit_image_nonzero_divisor g α β)

theorem adjoin_root_lift_fst (α β : AdjoinRoot g) (e : E) : (square_zero_root_hom g α β e).fst = AdjoinRoot.of g e := by
  have : (square_zero_projection g).comp (square_zero_root_hom g α β) = AdjoinRoot.of g :=
    IsLocalization.ringHom_ext (nonZeroDivisors BinaryPolynomial_1) (RingHom.ext fun m => by
      simp [square_zero_root_hom, IsLocalization.lift_eq, binary_polynomial_lift_fst, ι])
  exact RingHom.congr_fun this e

instance witt_vector_char_zero : CharZero (AdjoinRoot g) :=
  charZero_of_injective_ringHom (AdjoinRoot.of g).injective

def dual_number_lift_2 (u : E) (α β : AdjoinRoot g) : TrivSqZeroExt (AdjoinRoot g) (AdjoinRoot g) :=
  TrivSqZeroExt.inl (AdjoinRoot.root g) +
    TrivSqZeroExt.inr ((square_zero_root_hom g α β u).snd / (3 * AdjoinRoot.root g ^ 2))

theorem eval_adjoin_root_eq_zero (u : E) (hu : u ≠ 0) (hg : g = X ^ 3 - C u) (α β : AdjoinRoot g) :
    g.eval₂ (square_zero_root_hom g α β) (dual_number_lift_2 g u α β) = 0 := by
  have key : (X ^ 3 - C u : E[X]).eval₂ (AdjoinRoot.of g) (AdjoinRoot.root g) = 0 := by
    rw [← hg]; exact AdjoinRoot.eval₂_root g
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at key
  have hs : AdjoinRoot.root g ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), eq_comm, map_eq_zero_iff _ (AdjoinRoot.of g).injective] at key
    exact hu key
  rw [congrArg (fun q : E[X] => q.eval₂ (square_zero_root_hom g α β) (dual_number_lift_2 g u α β)) hg]
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
  ext
  · simp [dual_number_lift_2, adjoin_root_lift_fst, key]
  · simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_pow, dual_number_lift_2, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, add_zero, zero_add, TrivSqZeroExt.snd_zero, smul_eq_mul, nsmul_eq_mul]
    rw [show Nat.pred 3 = 2 from rfl]
    field_simp
    ring

end Dual

theorem shifted_polynomial_ratio_ne_zero (f : BinaryPolynomial_1) (a b : ℚ) (hm : f.Monic) (hd : 1 ≤ f.natDegree) :
    ι (f - C (C a)) / ι (f - C (C b)) ≠ 0 := by
  have hpos : 0 < f.degree := natDegree_pos_iff_degree_pos.1 hd
  have eva_108 : ∀ c : ℚ, ι (f - C (C c)) ≠ 0 := fun c => by
    refine (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomial_1 E)).2 ?_
    exact (hm.sub_of_left (lt_of_le_of_lt degree_C_le hpos)).ne_zero
  exact div_ne_zero (eva_108 a) (eva_108 b)

theorem exists_auxiliary_bivariate_polynomial (f : BinaryPolynomial_1) (a b : ℚ) (hm : f.Monic) (hd : 1 ≤ f.natDegree)
    (g : E[X]) [Fact (Irreducible g)] (hg : g = X ^ 3 - C (ι (f - C (C a)) / ι (f - C (C b)))) :
    ∃ Ψ : AdjoinRoot g → AdjoinRoot g →
        AdjoinRoot g →+* TrivSqZeroExt (AdjoinRoot g) (AdjoinRoot g),
      (∀ α β z, (Ψ α β z).fst = z) ∧ (∀ α β, (Ψ α β (AdjoinRoot.of g (ι (C X)))).snd = α) ∧
        ∀ α β, (Ψ α β (AdjoinRoot.of g (ι X))).snd = β := by
  set u := ι (f - C (C a)) / ι (f - C (C b))
  have hu : u ≠ 0 := shifted_polynomial_ratio_ne_zero f a b hm hd
  refine ⟨fun α β =>
    AdjoinRoot.lift (square_zero_root_hom g α β) (dual_number_lift_2 g u α β) (eval_adjoin_root_eq_zero g u hu hg α β),
    fun α β z => ?_, fun α β => ?_, fun α β => ?_⟩
  · induction z using AdjoinRoot.induction_on with
    | ih p =>
      rw [AdjoinRoot.lift_mk]
      change square_zero_projection g _ = _
      rw [hom_eval₂, ← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]
      congr 1
      · exact RingHom.ext fun e => adjoin_root_lift_fst g α β e
      · simp [dual_number_lift_2]
  · simp [AdjoinRoot.lift_of, square_zero_root_hom, IsLocalization.lift_eq, binary_polynomial_jet_map, ι]
  · simp [AdjoinRoot.lift_of, square_zero_root_hom, IsLocalization.lift_eq, binary_polynomial_jet_map, ι]

end SeparatingFormFamily

end w_arith.Deduction_1.RationalValues_1
