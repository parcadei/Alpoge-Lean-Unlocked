module
public import P.JacobianMinorDetNeZero_M92149
public import P.PolynomialSpecializationSizeBound_M26876
import P.FgAdjoinAndIsTranscendenceBasis_M56140
import P.ResidueCongrMul_M43385

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

namespace EffectiveForm_1
open w_arith.V.EffectiveForm_1

private theorem prime_power_window_bounds_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (n := b + 2) (by omega) (b + 2))).trans (hG.2 b)

private theorem le_iterate_of_prime_power_window_3 {G : ℕ → ℕ} (hG : Num_100 G) (k b : ℕ) : b ≤ G^[k] b :=
  Function.id_le_iterate_of_id_le (prime_power_window_bounds_1 hG) k b

section Val
variable {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F)

private theorem exists_extension_containing_rationals [CharZero K] [CharZero F] :
    ∃ z' : w_arith.V.FieldValuedPoint K F, (∀ a ∈ z.A, a ∈ z'.A ∧ z'.val a = z.val a) ∧
      ∀ q : ℚ, (q : K) ∈ z'.A := by
  let A' : Subring K :=
    { carrier := {y | ∃ n : ℕ, n ≠ 0 ∧ (n : K) * y ∈ z.A}
      mul_mem' := by
        rintro a b ⟨n, hn, ha⟩ ⟨n', hn', hb⟩
        refine ⟨n * n', mul_ne_zero hn hn', ?_⟩
        convert z.A.mul_mem ha hb using 1
        push_cast
        ring
      one_mem' := ⟨1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro a b ⟨n, hn, ha⟩ ⟨n', hn', hb⟩
        refine ⟨n * n', mul_ne_zero hn hn', ?_⟩
        convert z.A.add_mem (z.A.mul_mem (natCast_mem z.A n') ha)
          (z.A.mul_mem (natCast_mem z.A n) hb) using 1
        push_cast
        ring
      zero_mem' := ⟨1, one_ne_zero, by simp⟩
      neg_mem' := by
        rintro a ⟨n, hn, ha⟩
        exact ⟨n, hn, by simpa using z.A.neg_mem ha⟩ }
  have hcast : ∀ n : ℕ, n ≠ 0 → (n : F) ≠ 0 := fun n hn => Nat.cast_ne_zero.mpr hn
  have h_loc_18223 : ∀ (y : K) (n n' : ℕ), n ≠ 0 → n' ≠ 0 → (n : K) * y ∈ z.A → (n' : K) * y ∈ z.A →
      z.val ((n : K) * y) / n = z.val ((n' : K) * y) / n' := by
    intro y n n' hn hn' h h'
    have e1 := z.residue_congr_mul (natCast_mem z.A n') h
    have e2 := z.residue_congr_mul (natCast_mem z.A n) h'
    rw [z.val_nat_cast] at e1 e2
    have h_loc_7969 : (n' : K) * ((n : K) * y) = (n : K) * ((n' : K) * y) := by ring
    rw [h_loc_7969, e2] at e1
    rw [div_eq_div_iff (hcast n hn) (hcast n' hn')]
    linear_combination -e1
  let ψ : A' → F := fun y =>
    z.val ((Classical.choose y.2 : ℕ) * (y : K)) / (Classical.choose y.2 : ℕ)
  have hψ : ∀ (y : A') (n : ℕ), n ≠ 0 → (n : K) * y ∈ z.A → ψ y = z.val ((n : K) * y) / n :=
    fun y n hn h => h_loc_18223 _ _ _ (Classical.choose_spec y.2).1 hn (Classical.choose_spec y.2).2 h
  let φ' : A' →+* F :=
    { toFun := ψ
      map_one' := by
        rw [hψ 1 1 one_ne_zero (by simp)]
        simpa using z.val_nat_cast 1
      map_mul' := by
        rintro ⟨a, n, hn, ha⟩ ⟨b, n', hn', hb⟩
        have hab : ((n * n' : ℕ) : K) * (a * b) = ((n : K) * a) * ((n' : K) * b) := by
          push_cast; ring
        rw [hψ _ (n * n') (mul_ne_zero hn hn') (by
          simpa only [Subring.coe_mul, hab] using z.A.mul_mem ha hb), hψ ⟨a, n, hn, ha⟩ n hn ha,
          hψ ⟨b, n', hn', hb⟩ n' hn' hb]
        simp only [Subring.coe_mul]
        rw [hab, z.residue_congr_mul ha hb, Nat.cast_mul, mul_div_mul_comm]
      map_zero' := by
        rw [hψ 0 1 one_ne_zero (by simp)]
        simpa using z.val_nat_cast 0
      map_add' := by
        rintro ⟨a, n, hn, ha⟩ ⟨b, n', hn', hb⟩
        have hA : (n' : K) * ((n : K) * a) ∈ z.A := z.A.mul_mem (natCast_mem z.A n') ha
        have hB : (n : K) * ((n' : K) * b) ∈ z.A := z.A.mul_mem (natCast_mem z.A n) hb
        have hab : ((n * n' : ℕ) : K) * (a + b) =
            (n' : K) * ((n : K) * a) + (n : K) * ((n' : K) * b) := by
          push_cast; ring
        rw [hψ _ (n * n') (mul_ne_zero hn hn') (by
          simpa only [Subring.coe_add, hab] using z.A.add_mem hA hB), hψ ⟨a, n, hn, ha⟩ n hn ha,
          hψ ⟨b, n', hn', hb⟩ n' hn' hb]
        simp only [Subring.coe_add]
        rw [hab, z.has_value_at_add hA hB, z.residue_congr_mul (natCast_mem z.A n') ha,
          z.residue_congr_mul (natCast_mem z.A n) hb, z.val_nat_cast, z.val_nat_cast, Nat.cast_mul]
        field_simp [hcast n hn, hcast n' hn'] }
  have hmem : ∀ a ∈ z.A, a ∈ A' := fun a ha => ⟨1, one_ne_zero, by simpa using ha⟩
  refine ⟨⟨A', φ'⟩, fun a ha => ⟨hmem a ha, ?_⟩, fun q => ⟨q.den, q.den_ne_zero, ?_⟩⟩
  · rw [w_arith.V.FieldValuedPoint.val_eq_hom_of_mem ⟨A', φ'⟩ (hmem a ha)]
    change ψ ⟨a, hmem a ha⟩ = _
    rw [hψ _ 1 one_ne_zero (by simpa using ha)]
    simp
  · have hq : (q.den : K) * (q : K) = q.num := by
      rw [Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]
    rw [hq]
    exact intCast_mem z.A q.num

end Val

variable {G w' : ℕ → ℕ} {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F]
  {T₀ : Finset ι} {ρ₀ : ι → MvPolynomial ι ℤ} {x : ι → F} {m₀ : ℕ}

omit [CharZero F] in
theorem PolynomialSystemRefinement.polynomial_window_estimate (S : PolynomialSystemRefinement G w' T₀ ρ₀ x m₀) (hG : Num_100 G) (j : ℕ)
    (hw' : G^[j + 3] S.m ≤ w' S.m)
    (hnorm : Pol_100.rational_matrix_height_condition G) (h_loc_11860 : Pol_100.IsIntegralPlanePresentation G) (hgen : Field.coordinate_condition_of_specialization)
    (hcard : Fintype.card ι ≤ m₀)
    (h : MvPolynomial ι ℤ) (hh : Bounded_1 (G^[j + 1] S.m) h) (hx : aeval x h = 0) :
    aeval S.w h = 0 := by
  by_contra eva_108
  have hm : S.m ≤ G^[j + 1] S.m := le_iterate_of_prime_power_window_3 hG _ _
  have stable_subspace_of_commuting_span : ¬ Exceptional_1 (G (max (G^[j + 1] S.m) (G (G^[j + 1] S.m)))) fun t : S.T => x t := by
    intro hE
    apply S.not_exceptional
    refine Exceptional_1.mono ?_ hE
    rw [max_eq_right (prime_power_window_bounds_1 hG _)]
    simpa only [Function.iterate_succ_apply'] using hw'
  exact polynomial_specialization_size_bound hnorm h_loc_11860 hgen S.etale
    (fun i hi => Bounded_1.mono hm (S.bounded i hi)) (hcard.trans (S.index_and_power_bounds.trans hm)) S.w S.spec
    S.rel S.indep stable_subspace_of_commuting_span h hh eva_108 hx

theorem PolynomialSystemRefinement.cone_condition_of_prime_windows (S : PolynomialSystemRefinement G w' T₀ ρ₀ x m₀) (hG : Num_100 G) (j : ℕ)
    (hj : 1 ≤ j) (hw' : G^[j + 3] S.m ≤ w' S.m)
    (hnorm : Pol_100.rational_matrix_height_condition G) (h_loc_11860 : Pol_100.IsIntegralPlanePresentation G) (hgen : Field.coordinate_condition_of_specialization)
    (h_loc_7363 : Field.log_height_bound_of_nonvanishing G) (hcard : Fintype.card ι ≤ m₀) (𝒢 : Finset S.K)
    (h𝒢 : Field.subgroup_growth_condition (G^[j] S.m) (fun t : S.T => S.w t) 𝒢) :
    ∃ φ : w_arith.V.FieldValuedPoint S.K F, (∀ f ∈ 𝒢, f ∈ φ.A) ∧ (∀ i, S.w i ∈ φ.A ∧ φ.val (S.w i) = x i) ∧
      ∀ q : ℚ, (q : S.K) ∈ φ.A := by
  let E : FinitelyIndexedField := { K := S.K, τ := {t // t ∈ S.T}, y := fun t => S.w t, indep := S.indep }
  have h_le_4151 : G S.m ≤ G^[j] S.m := by
    simpa using Monotone.monotone_iterate_of_le_map hG.1 (prime_power_window_bounds_1 hG S.m) hj
  have hι : Fintype.card ι ≤ G^[j] S.m := hcard.trans (S.index_and_power_bounds.trans (le_iterate_of_prime_power_window_3 hG _ _))
  have extended_function_family : E.Inv_100 (G^[j] S.m) S.w :=
    ⟨(Fintype.card_subtype_le _).trans hι, hι, fun l => Alg_102.mono h_le_4151 (S.size l)⟩
  obtain ⟨H, h_loc_24104, h_loc_4279, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := h_loc_7363 E (G^[j] S.m) ι S.w 𝒢 extended_function_family S.gen_eq_top h𝒢
  have h_loc_19992 : Bounded_1 (G^[j + 1] S.m) H := by rwa [Function.iterate_succ_apply']
  have h_loc_17913 : aeval x H ≠ 0 := fun hx =>
    h_loc_4279 (S.polynomial_window_estimate hG j hw' hnorm h_loc_11860 hgen hcard H h_loc_19992 hx)
  obtain ⟨z, h_loc_22566, hzw⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings F x S.spec h_loc_17913
  obtain ⟨z', hz', hq⟩ := exists_extension_containing_rationals z
  exact ⟨z', fun f hf => (hz' f (h_loc_22566 f hf)).1,
    fun i => ⟨(hz' _ (hzw i).1).1, (hz' _ (hzw i).1).2.trans (hzw i).2⟩, hq⟩

end EffectiveForm_1

end Corollaries_1.GeneratedCotangent_1
