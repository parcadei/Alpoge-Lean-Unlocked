module
public import P.NonarchimedeanPlaceBound_M37235
public import P.FgAdjoinAndIsTranscendenceBasis_M56140

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial w_arith.V.EffectiveForm_1

section projective_valuation_matrix_condition
variable {e : ℕ} {ι τ E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]

private theorem aeval_option_eq_eval {R σ A : Type} [CommRing R] [CommRing A] [Algebra R A] (a : A) (v : σ → A)
    (P : MvPolynomial (Option σ) R) :
    aeval (fun o : Option σ => o.elim a v) P = (optionEquivLeft R σ P).eval₂ (aeval v).toRingHom a := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem projective_valuation_matrix_condition.mono {e' : ℕ} {W : ι → Ω} {T : Finset ι} {w : ι → E} (h : projective_valuation_matrix_condition e W T w) (he : e' ≤ e) :
    projective_valuation_matrix_condition e' W T w :=
  ⟨h.1, fun hx => h.2 (hx.mono he)⟩

theorem projective_condition_of_nonvanishing [CharZero E] {W : ι → Ω} {T : Finset ι} {w : ι → E} (hs : is_specialization_over E W w)
    (hind : AlgebraicIndependent E fun t : T => W t)
    (h : ∀ H : MvPolynomial ι ℤ, Bounded_1 e H → aeval W H ≠ 0 → aeval w H ≠ 0) : projective_valuation_matrix_condition e W T w := by
  refine ⟨hs, ?_⟩
  rintro ⟨H, h_ne_zero_173, h_loc_24104, h_loc_9833⟩
  refine h (rename Subtype.val H) (h_loc_24104.rename _) ?_ ?_
  · rw [aeval_rename]
    intro h0
    apply h_ne_zero_173
    have h1 : aeval (fun t : T => W t) (MvPolynomial.map (algebraMap ℤ E) H) = 0 := by
      rw [aeval_map_algebraMap]; exact h0
    have h2 := algebraicIndependent_iff.1 hind _ h1
    exact MvPolynomial.map_injective _ (RingHom.injective_int _) (by rw [h2, map_zero])
  · rw [aeval_rename]; exact h_loc_9833

theorem is_specialization_over.specializes_adjoin_inverse {W : ι → Ω} {w : ι → E} (hs : is_specialization_over E W w) (B : MvPolynomial ι E)
    (hB : aeval w B ≠ 0) :
    is_specialization_over E (fun o : Option ι => o.elim (aeval W B)⁻¹ W) (fun o : Option ι => o.elim (aeval w B)⁻¹ w) := by
  classical
  have hB' : aeval W B ≠ 0 := fun h0 => hB (hs B h0)
  intro Q hQ
  obtain ⟨p, hp⟩ : ∃ p, p = optionEquivLeft E ι Q := ⟨_, rfl⟩
  have key : ∀ {A : Type} [Field A] [Algebra E A] (v : ι → A), aeval v B ≠ 0 →
      aeval (fun o : Option ι => o.elim (aeval v B)⁻¹ v) Q * aeval v B ^ p.natDegree =
        aeval v (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * B ^ (p.natDegree - i)) := by
    intro A _ _ v wed_100
    rw [aeval_option_eq_eval, ← hp, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self _), Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have nonnegative_scale_3 : i ≤ p.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [map_mul, map_pow]
    change aeval v (p.coeff i) * ((aeval v) B)⁻¹ ^ i * (aeval v) B ^ p.natDegree = _
    rw [mul_assoc, inv_pow, pow_sub₀ _ wed_100 nonnegative_scale_3, mul_comm (_⁻¹)]
  have h1 := key W hB'
  rw [hQ, zero_mul] at h1
  have h2 := key w hB
  rw [hs _ h1.symm] at h2
  exact (mul_eq_zero.1 h2).resolve_right (pow_ne_zero _ hB)

theorem algebraic_size_of_nonzero_eval [CharZero E] {W : ι → Ω} {w : ι → E} (hs : is_specialization_over E W w) (j : τ → ι)
    (hind : AlgebraicIndependent E (W ∘ j)) (hw : ¬ Exceptional_1 e (w ∘ j)) (A : MvPolynomial ι E)
    (hA : Alg_102 e (W ∘ j) (aeval W A)) (h0 : aeval W A ≠ 0) : aeval w A ≠ 0 := by
  classical
  intro h_loc_2200
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_9833⟩ := hA
  obtain ⟨p, hp⟩ : ∃ p, p = optionEquivLeft ℤ τ H := ⟨_, rfl⟩
  have hp0 : p ≠ 0 := fun h => h_ne_zero_173 ((optionEquivLeft ℤ τ).injective (by rw [← hp, h, map_zero]))
  obtain ⟨m, hm⟩ : ∃ m, m = p.natTrailingDegree := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : Polynomial.X ^ m ∣ p :=
    Polynomial.X_pow_dvd_iff.2 fun _ hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hm ▸ hd)
  have tan_101 : q.coeff 0 = p.trailingCoeff := by
    rw [Polynomial.trailingCoeff, ← hm, hq]
    simp [Polynomial.coeff_X_pow_mul']
  have hqa : q.eval₂ (aeval (W ∘ j)).toRingHom (aeval W A) = 0 := by
    rw [aeval_option_eq_eval, ← hp, hq, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h_loc_9833
    exact (mul_eq_zero.1 h_loc_9833).resolve_left (pow_ne_zero _ h0)
  have key : ∀ {B : Type} [CommRing B] [Algebra E B] (v : ι → B),
      aeval v ((q.map ((MvPolynomial.map (algebraMap ℤ E)).comp (rename j).toRingHom)).eval A) =
        q.eval₂ (aeval (v ∘ j)).toRingHom (aeval v A) := by
    intro B _ _ v
    rw [Polynomial.eval, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    congr 1
    exact MvPolynomial.ringHom_ext (fun r => by simp) fun i => by simp
  have h1 := hs _ ((key W).trans hqa)
  rw [key, h_loc_2200, Polynomial.eval₂_at_zero, tan_101] at h1
  refine hw ⟨p.trailingCoeff, mt Polynomial.trailingCoeff_eq_zero.1 hp0, ?_, h1⟩
  rw [Polynomial.trailingCoeff, hp]
  exact h_loc_24104.option_equiv_coeff_constant _

theorem projective_valuation_matrix_condition.rational_eval_of_projective_valuation [CharZero E] {W : ι → Ω} {T : Finset ι} {w : ι → E} (h : projective_valuation_matrix_condition e W T w)
    (hind : AlgebraicIndependent E fun t : T => W t) {a : Ω} (A B : MvPolynomial ι E) (hB : aeval w B ≠ 0)
    (ha : a * aeval W B = aeval W A) (hsize : Alg_102 e (fun t : T => W t) a) (h0 : a ≠ 0) :
    aeval w A ≠ 0 := by
  have hB' : aeval W B ≠ 0 := fun h0 => hB (h.1 B h0)
  have exi_115 : ∀ {F : Type} [Field F] [Algebra E F] (v : ι → F) (u : F),
      aeval (fun o : Option ι => o.elim u v) (X none * rename some A) = u * aeval v A := by
    intro F _ _ v u
    rw [map_mul, aeval_X, aeval_rename]
    rfl
  have ha' : aeval (fun o : Option ι => o.elim (aeval W B)⁻¹ W) (X none * rename some A) = a := by
    rw [exi_115, ← ha]
    field_simp
  have key := algebraic_size_of_nonzero_eval (h.1.specializes_adjoin_inverse B hB) (fun t : T => some (t : ι)) hind h.2
    (X none * rename some A) (by rw [ha']; exact hsize) (by rw [ha']; exact h0)
  exact fun hA => key (by rw [exi_115, hA, mul_zero])

end projective_valuation_matrix_condition

theorem bounded_exceptional_finset.mono {g g' : ℕ} {E : Type} [Field E] {V : Finset E} (h : bounded_exceptional_finset g V) (hg : g ≤ g') :
    bounded_exceptional_finset g' V :=
  ⟨h.1.trans hg, fun t ht => (h.2 t ht).mono hg⟩

theorem bounded_exceptional_finset.homogeneous_ideal_linear_specialization {g g' : ℕ} {E : Type} [Field E] [DecidableEq E] {V V' : Finset E} (h : bounded_exceptional_finset g V)
    (h' : bounded_exceptional_finset g' V') : bounded_exceptional_finset (g + g') (V ∪ V') := by
  refine ⟨(Finset.card_union_le V V').trans (Nat.add_le_add h.1 h'.1), fun t ht => ?_⟩
  rcases Finset.mem_union.1 ht with ht | ht
  · exact (h.2 t ht).mono (Nat.le_add_right g g')
  · exact (h'.2 t ht).mono (Nat.le_add_left g' g)

namespace SmoothHomogeneousPresentation

theorem homogeneous_chart_data.mono {S : SmoothHomogeneousPresentation} {g g' : ℕ} {θ : S.k} (h : S.homogeneous_chart_data g θ) (hg : g ≤ g') : S.homogeneous_chart_data g' θ := by
  obtain ⟨hι, hD, hL⟩ := h
  obtain ⟨h1, ⟨μ, hμ, hb, hz⟩, h3, h4, h5, abv_100, h7, h_loc_9582⟩ := hD
  refine ⟨hι, ⟨h1, ⟨μ, hμ, hb.mono hg, hz⟩, h3.trans hg, h4.trans hg, h5.trans hg, abv_100.trans hg, fun i => ?_,
    fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨q, hq, e⟩ := h7 i; exact ⟨q, hq.mono hg, e⟩
  · obtain ⟨q, hq, e⟩ := h_loc_9582 a b l; exact ⟨q, hq.mono hg, e⟩
  · obtain ⟨q, hq, e⟩ := hL j l; exact ⟨q, hq.mono hg, e⟩

theorem field_point_coordinate_condition_1.mono {S : SmoothHomogeneousPresentation} {g g' : ℕ} {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    {δ : S.G.FieldValuedPoint L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L} {T : Finset (Fin (S.r + 1))}
    (h : S.field_point_coordinate_condition_1 g δ o b T) (hg : g ≤ g') : S.field_point_coordinate_condition_1 g' δ o b T :=
  ⟨h.1, h.2.1, h.2.2.1, fun l => (h.2.2.2 l).mono hg⟩

theorem number_field_parameter_condition.mono {S : SmoothHomogeneousPresentation} {g g' : ℕ} {θ : S.k} (h : S.number_field_parameter_condition g θ) (hg : g ≤ g') : S.number_field_parameter_condition g' θ := by
  obtain ⟨hS, hΛ, K₀, ist_101, ite_101, ite_102, fou_104, Z, h_loc_18639, ζ, T₀, int_109, hloc⟩ := h
  exact ⟨hS.mono hg, hΛ, K₀, ist_101, ite_101, ite_102, fou_104, Z, h_loc_18639, ζ, T₀, int_109.mono hg, hloc⟩

def PointSubgroupData.mono {S : SmoothHomogeneousPresentation} {g g' : ℕ} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {P : S.G.FieldValuedPoint Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (Ψ : S.PointSubgroupData g P o ξ T) (hg : g ≤ g') : S.PointSubgroupData g' P o ξ T where
  H := Ψ.H
  Q := Ψ.Q
  η := Ψ.η
  p := Ψ.p
  lam := Ψ.lam
  n := Ψ.n
  V := Ψ.V
  sized := Ψ.sized.mono hg
  basis := Ψ.basis
  is_unit_of_invertible_change := ⟨Ψ.is_unit_of_invertible_change.1, Ψ.is_unit_of_invertible_change.2.1, fun l => (Ψ.is_unit_of_invertible_change.2.2 l).mono hg⟩
  polynomial_component_1 := Ψ.polynomial_component_1
  alg_of_size_sub := by obtain ⟨o', b, T', h⟩ := Ψ.alg_of_size_sub; exact ⟨o', b, T', h.mono hg⟩
  le := Ψ.le
  exists_pow_eq_point := Ψ.exists_pow_eq_point
  index := ⟨Ψ.index.1, Ψ.index.2.1.trans hg, Ψ.index.2.2⟩
  constants := ⟨Ψ.constants.1.mono hg, Ψ.constants.2.1.trans hg, Ψ.constants.2.2⟩
  frame := Ψ.frame
  scalar_mul_matrix_eq_zero := Ψ.scalar_mul_matrix_eq_zero
  polynomial_condition_of_descent := Ψ.polynomial_condition_of_descent

end SmoothHomogeneousPresentation
end Corollaries_1.LogCotangent_1
