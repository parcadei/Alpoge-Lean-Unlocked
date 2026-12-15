module
public import P.IsScalarMatrix_M39924
public import P.LogAbsNormPos_M11957
public import P.OnePointOrderMul_M68758

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {L : Type} [Field L] [NumberField L]

private theorem finite_place_valuation_nat_cast_le_one (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) :
    w.valuation L (n : L) ≤ 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) n, HeightOneSpectrum.valuation_of_algebraMap]
  exact w.intValuation_le_one _

private theorem nat_cast_mem_prime_of_valuation_lt_one {w : HeightOneSpectrum (𝓞 L)} {n : ℕ}
    (hw : w.valuation L (n : L) < 1) : (n : 𝓞 L) ∈ w.asIdeal := by
  rw [← map_natCast (algebraMap (𝓞 L) L) n, HeightOneSpectrum.valuation_of_algebraMap] at hw
  exact (w.intValuation_lt_one_iff_mem _).1 hw

theorem finite_place_order_zero_of_not_dvd {w : HeightOneSpectrum (𝓞 L)} {l n : ℕ} (hl : l.Prime)
    (hw : w.valuation L (l : L) < 1) (hn : ¬ l ∣ n) : finite_place_order w (n : L) = 0 := by
  have h_loc_20566 := nat_cast_mem_prime_of_valuation_lt_one hw
  have h_loc_16518 : (n : 𝓞 L) ∉ w.asIdeal := by
    intro h_loc_16518
    obtain ⟨a, b, hab⟩ : IsCoprime (l : ℤ) (n : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hl).2 hn)
    have h1 : (a : 𝓞 L) * (l : 𝓞 L) + (b : 𝓞 L) * (n : 𝓞 L) = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 L) hab
    apply w.isPrime.ne_top
    rw [Ideal.eq_top_iff_one, ← h1]
    exact add_mem (Ideal.mul_mem_left _ _ h_loc_20566) (Ideal.mul_mem_left _ _ h_loc_16518)
  exact normalized_j_radical_bound.finite_place_order_nat_eq_zero w h_loc_16518 (dvd_pow_self n one_ne_zero)

theorem order_pos_of_valuation_lt_one_2 {w : HeightOneSpectrum (𝓞 L)} {l : ℕ} (hl : l ≠ 0)
    (hw : w.valuation L (l : L) < 1) :
    0 < finite_place_order w (l : L) := by
  have h := normalized_j_radical_bound.one_le_finite_place_order w hl (nat_cast_mem_prime_of_valuation_lt_one hw)
  exact lt_of_lt_of_le one_pos h

private theorem prime_eq_of_valuation_lt_one {w : HeightOneSpectrum (𝓞 L)} {l l' : ℕ} (hl : l.Prime)
    (hl' : l'.Prime) (h : w.valuation L (l : L) < 1) (h' : w.valuation L (l' : L) < 1) :
    l = l' := by
  by_contra eva_108
  have h0 := finite_place_order_zero_of_not_dvd hl h
    (fun hd => eva_108 ((Nat.prime_dvd_prime_iff_eq hl hl').1 hd))
  have hpos := order_pos_of_valuation_lt_one_2 hl'.ne_zero h'
  omega

private theorem finite_place_order_sum_nat_cast {l : ℕ} (hl : l ≠ 0) :
    ∑ᶠ w : HeightOneSpectrum (𝓞 L), (finite_place_order w (l : L) : ℝ) * log (Ideal.absNorm w.asIdeal) =
      finrank ℚ L * log l := by
  rw [(dedekind_field_bound_holds L (l : L)).2.1 (Nat.cast_ne_zero.2 hl)]
  simp only [map_natCast, Complex.norm_natCast, Finset.sum_const, Finset.card_univ,
    NumberField.Embeddings.card, nsmul_eq_mul]

theorem exists_finite_place_approximation (P : Finset ℕ) (hP : ∀ l ∈ P, l.Prime) :
    ∃ (T : Finset (HeightOneSpectrum (𝓞 L))) (r : HeightOneSpectrum (𝓞 L) → ℕ),
      (∀ w ∈ T, r w ∈ P ∧ w.valuation L (r w : L) < 1) ∧
      ∑ w ∈ T, (finite_place_order w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal) =
        finrank ℚ L * ∑ l ∈ P, log l := by
  have hfin : ∀ l : ℕ, (Function.support fun w : HeightOneSpectrum (𝓞 L) =>
      finite_place_order w (l : L)).Finite := fun l => (dedekind_field_bound_holds L (l : L)).1
  set S : ℕ → Finset (HeightOneSpectrum (𝓞 L)) := fun l => (hfin l).toFinset with h_loc_17124
  have hS : ∀ l ∈ P, ∀ w, w ∈ S l ↔ w.valuation L (l : L) < 1 := by
    intro l hl w
    have hx : (l : L) ≠ 0 := Nat.cast_ne_zero.2 (hP l hl).ne_zero
    simp only [h_loc_17124, Set.Finite.mem_toFinset, Function.mem_support]
    rw [show finite_place_order w (l : L) = normalized_j_radical_bound.finite_place_order w (l : L) from rfl,
      normalized_j_radical_bound.order_ne_zero_iff_valuation_ne_one w hx]
    exact ⟨fun h => lt_of_le_of_ne (finite_place_valuation_nat_cast_le_one w l) h, ne_of_lt⟩
  set r : HeightOneSpectrum (𝓞 L) → ℕ :=
    fun w => if h : ∃ l ∈ P, w ∈ S l then h.choose else 0 with h_arg_5195
  have hr : ∀ l ∈ P, ∀ w ∈ S l, r w = l := by
    intro l hl w hw
    have h : ∃ l ∈ P, w ∈ S l := ⟨l, hl, hw⟩
    simp only [h_arg_5195, h, ↓reduceDIte]
    obtain ⟨h_loc_21733, h_mem_621⟩ := h.choose_spec
    exact prime_eq_of_valuation_lt_one (hP _ h_loc_21733) (hP l hl) ((hS _ h_loc_21733 w).1 h_mem_621) ((hS l hl w).1 hw)
  have hdisj : (P : Set ℕ).PairwiseDisjoint S := by
    intro l hl l' hl' eva_108
    rw [Function.onFun, Finset.disjoint_left]
    intro w h1 h2
    exact eva_108 ((hr l hl w h1).symm.trans (hr l' hl' w h2))
  refine ⟨P.biUnion S, r, ?_, ?_⟩
  · intro w hw
    obtain ⟨l, hl, hwl⟩ := Finset.mem_biUnion.1 hw
    rw [hr l hl w hwl]
    exact ⟨hl, (hS l hl w).1 hwl⟩
  · rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.sum_congr rfl fun w hw => by rw [hr l hl w hw],
      ← finite_place_order_sum_nat_cast (L := L) (hP l hl).ne_zero]
    refine (finsum_eq_sum_of_support_subset _ ?_).symm
    intro w hw
    rw [Function.mem_support] at hw
    simp only [Finset.mem_coe, h_loc_17124, Set.Finite.mem_toFinset, Function.mem_support]
    intro h0
    exact hw (by rw [h0]; simp)

theorem finite_residue_embeddings (F : Type) [Field F] [NumberField F] : Finite (F →+* L) :=
  inferInstance

theorem card_embeddings_le_finrank (F : Type) [Field F] [NumberField F] : Nat.card (F →+* L) ≤ finrank ℚ F := by
  rw [Nat.card_congr (RingHom.equivRatAlgHom F L)]
  have h := cardinalMk_algHom ℚ F L
  rw [Module.finrank_linearMap_self, ← Nat.cast_card] at h
  exact_mod_cast h

end Corollaries_1.SubspaceDegree
