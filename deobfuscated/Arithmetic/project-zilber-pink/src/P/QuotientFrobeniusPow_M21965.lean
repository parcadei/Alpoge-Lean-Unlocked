import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.SumExEqIteDvd_M71685
import P.CardCharacterGroupEq_M59208

namespace Deduction_1
namespace is_admissible_shift

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private theorem quotient_frobenius_pow {σ : Gal(L/K)} {Q : Ideal (𝓞 L)}
    (hσ : IsArithFrobAt (𝓞 K) σ Q) (j : ℕ) (x : 𝓞 L) :
    Ideal.Quotient.mk Q ((σ ^ j) • x) =
      Ideal.Quotient.mk Q x ^ (Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ^ j) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_smul, pow_succ, pow_mul, ← ih]
    exact hσ.mk_apply _

private theorem frobenius_pow_mem_inertia_iff {σ : Gal(L/K)} {Q : Ideal (𝓞 L)}
    [Q.IsMaximal] (hσ : IsArithFrobAt (𝓞 K) σ Q) (j : ℕ) :
    σ ^ j ∈ Q.inertia Gal(L/K) ↔ Q.inertiaDeg (𝓞 K) ∣ j := by
  have projection_intertwines_matrix : (Q.under (𝓞 K)).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal Q
  let : Field (𝓞 K ⧸ Q.under (𝓞 K)) := Ideal.Quotient.field _
  let : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  let : Fintype (𝓞 K ⧸ Q.under (𝓞 K)) := Fintype.ofFinite _
  have : Q.LiesOver (Q.under (𝓞 K)) := ⟨rfl⟩
  rw [Ideal.inertiaDeg_eq_of_isMaximal (Q.under (𝓞 K)) Q,
    ← FiniteField.orderOf_frobeniusAlgHom (𝓞 K ⧸ Q.under (𝓞 K)) (𝓞 L ⧸ Q),
    orderOf_dvd_iff_pow_eq_one, Ideal.mem_inertia]
  constructor
  · intro h
    refine AlgHom.ext fun y => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, AlgHom.one_apply,
      ← Nat.card_eq_fintype_card]
    beta_reduce
    rw [← quotient_frobenius_pow hσ]
    exact Ideal.Quotient.eq.2 (h x)
  · intro h x
    rw [← Ideal.Quotient.eq, quotient_frobenius_pow hσ, Nat.card_eq_fintype_card]
    have := DFunLike.congr_fun h (Ideal.Quotient.mk Q x)
    rwa [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, AlgHom.one_apply] at this

open scoped Classical in
theorem sum_ideal_character_pow (hr : dirichlet_series_condition_1) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (v : HeightOneSpectrum (𝓞 K)) {j : ℕ} (hj : 1 ≤ j) :
    ∑ ψ ∈ sum_ex_eq_ite_dvd_1 K L, (ideal_character_of_galois_character hr ψ).toFun v.asIdeal ^ j =
      if v.asIdeal.inertiaDegIn (𝓞 L) ∣ j then
        (((v.asIdeal.primesOver (𝓞 L)).ncard * v.asIdeal.inertiaDegIn (𝓞 L) : ℕ) : ℂ) else 0 := by
  set p := v.asIdeal
  have : p.IsMaximal := v.isPrime.isMaximal v.ne_bot
  obtain ⟨Q, h_loc_17785, hQp⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
  have h_loc_14332 : Q.under (𝓞 K) = p := (Ideal.LiesOver.over (P := Q) (p := p)).symm
  have com_102 : ∀ ψ : Gal(L/K) →* ℂˣ, (ideal_character_of_galois_character hr ψ).toFun p =
      if ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1 then ((ψ σ : ℂˣ) : ℂ) else 0 := by
    intro ψ
    rw [← h_loc_14332]
    exact (hr K L ψ).choose_spec.1 Q σ hσ
  have hsum : ∑ ψ ∈ sum_ex_eq_ite_dvd_1 K L, (ideal_character_of_galois_character hr ψ).toFun p ^ j =
      ∑ ψ ∈ sum_ex_eq_ite_dvd_1 K L, (if ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1 then
        ((ψ (σ ^ j) : ℂˣ) : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [com_102]
    split_ifs
    · simp [map_pow]
    · exact zero_pow (by omega)
  rw [hsum]
  have h_loc_2977 := sum_characters_trivial_on_subgroup_1 hab (Q.inertia Gal(L/K)) (σ ^ j)
  trans (if σ ^ j ∈ Q.inertia Gal(L/K) then
    ((Nat.card Gal(L/K) / Nat.card (Q.inertia Gal(L/K)) : ℕ) : ℂ) else 0)
  · convert h_loc_2977
    ext ψ
    simp [sum_ex_eq_ite_dvd_1]
  have exists_weighted_homogeneous_monic_relation : p.inertiaDegIn (𝓞 L) = Q.inertiaDeg (𝓞 K) :=
    Ideal.inertiaDegIn_eq_inertiaDeg p Q Gal(L/K)
  by_cases hf : p.inertiaDegIn (𝓞 L) ∣ j
  · rw [ite_eq_left ((frobenius_pow_mem_inertia_iff hσ j).2 (exists_weighted_homogeneous_monic_relation ▸ hf)), ite_eq_left hf]
    congr 1
    have key := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := Gal(L/K)) p Q
    rw [← exists_weighted_homogeneous_monic_relation] at key
    have hI : 0 < Nat.card (Q.inertia Gal(L/K)) := Nat.card_pos
    rw [← key, mul_right_comm, Nat.mul_div_cancel _ hI]
  · rw [ite_eq_right (fun h => hf (exists_weighted_homogeneous_monic_relation ▸ (frobenius_pow_mem_inertia_iff hσ j).1 h)), ite_eq_right hf]

end

end is_admissible_shift
end Deduction_1
