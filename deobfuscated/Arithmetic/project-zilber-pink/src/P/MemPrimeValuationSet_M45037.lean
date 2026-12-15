module
public import P.PadicComplexValuation_M73159
public import P.GaloisPrimeWeight_M29208
public import P.AbsNormEqPrimeAndUnramified_M44806
public import P.KerMaximalAndLiesOver_M07723

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped BigOperators NumberField
noncomputable section

namespace com_125.Field.Quantitative_1.prime_splitting_condition_1
open com_125.Field Ari_102

variable {L : Type} [Field L] [NumberField L]

theorem card_residue_homs_eq_finrank (P : Nat.Primes) (hP : Num_100 L P) :
    Nat.card (𝓞 L →+* prime_field_alg_closure P) = Module.finrank ℚ L := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact com_125.Field.card_residue_maps_eq_finrank (L := L) (P : ℕ) hP

theorem finite_residue_embeddings (P : Nat.Primes) (hP : Num_100 L P) : Finite (𝓞 L →+* prime_field_alg_closure P) := by
  apply Nat.finite_of_card_ne_zero
  rw [card_residue_homs_eq_finrank P hP]
  exact (Module.finrank_pos (R := ℚ) (M := L)).ne'

theorem group_scheme_of_fiber_conditions (S : Finset Nat.Primes) : {p : PadicComplexValuation L | p.1.P ∈ S}.Finite := by
  haveI : ∀ P : {P : Nat.Primes // P ∈ S ∧ Num_100 L P}, Finite (𝓞 L →+* prime_field_alg_closure P.1) :=
    fun P => finite_residue_embeddings P.1 P.2.2
  haveI : Finite {P : Nat.Primes // P ∈ S ∧ Num_100 L P} :=
    ((S.finite_toSet).subset fun P hP => hP.1).to_subtype
  refine (Set.finite_range (fun x : (Σ P : {P : Nat.Primes // P ∈ S ∧ Num_100 L P}, (𝓞 L →+* prime_field_alg_closure P.1)) =>
    (⟨⟨x.1.1, x.2⟩, x.1.2.2⟩ : PadicComplexValuation L))).subset ?_
  rintro ⟨⟨P, ι⟩, hg⟩ hP
  exact ⟨⟨⟨P, hP, hg⟩, ι⟩, rfl⟩

theorem card_places_over_prime_eq_subtype (T : Finset (PadicComplexValuation L)) (P : Nat.Primes) (hP : Num_100 L P)
    (R : (𝓞 L →+* prime_field_alg_closure P) → Prop) (hT : ∀ ι, (⟨⟨P, ι⟩, hP⟩ : PadicComplexValuation L) ∈ T ↔ R ι) :
    (T.filter (fun p => p.1.P = P)).card = Nat.card {ι // R ι} := by
  rw [← Nat.card_eq_finsetCard]
  symm
  refine Nat.card_eq_of_bijective
    (fun ι => (⟨⟨⟨P, ι.1⟩, hP⟩, Finset.mem_filter.2 ⟨(hT ι.1).2 ι.2, rfl⟩⟩ :
      (T.filter (fun p => p.1.P = P) : Set (PadicComplexValuation L)))) ⟨?_, ?_⟩
  · intro a b h
    have h1 := congrArg (fun p : PadicComplexValuation L => p.1) (Subtype.ext_iff.1 h)
    exact Subtype.ext (eq_of_heq (Pair.mk.inj h1).2)
  · rintro ⟨⟨⟨P', ι⟩, hg⟩, hm⟩
    obtain ⟨h_le_4108, h_loc_18133⟩ := Finset.mem_filter.1 hm
    change P' = P at h_loc_18133
    subst h_loc_18133
    exact ⟨⟨ι, (hT ι).1 h_le_4108⟩, rfl⟩

theorem card_places_outside_window_eq_zero (T : Finset (PadicComplexValuation L)) (P : Nat.Primes) (hP : ¬ Num_100 L P) :
    (T.filter (fun p => p.1.P = P)).card = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ hp => hP (hp ▸ p.2))

end com_125.Field.Quantitative_1.prime_splitting_condition_1

namespace com_125.Field.Quantitative_1
open com_125.Field com_125.Field.Quantitative_1.prime_splitting_condition_1 Ari_102

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def galois_prime_places (σ : L ≃ₐ[ℚ] L) (S : Finset Nat.Primes) : Finset (PadicComplexValuation L) :=
  if h : {p : PadicComplexValuation L | p.1.P ∈ S ∧ ∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ)}.Finite then h.toFinset else ∅

open Classical in
def places_above_primes (S : Finset Nat.Primes) : Finset (PadicComplexValuation L) :=
  if h : {p : PadicComplexValuation L | p.1.P ∈ S}.Finite then h.toFinset else ∅

theorem mem_galois_prime_places (σ : L ≃ₐ[ℚ] L) (S : Finset Nat.Primes) (p : PadicComplexValuation L) :
    p ∈ galois_prime_places σ S ↔ p.1.P ∈ S ∧ ∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ) := by
  unfold galois_prime_places
  rw [dif_pos ((group_scheme_of_fiber_conditions S).subset fun q hq => hq.1), Set.Finite.mem_toFinset]
  rfl

theorem mem_prime_valuation_set (S : Finset Nat.Primes) (p : PadicComplexValuation L) : p ∈ places_above_primes S ↔ p.1.P ∈ S := by
  unfold places_above_primes
  rw [dif_pos (group_scheme_of_fiber_conditions S), Set.Finite.mem_toFinset]
  rfl

theorem sum_galois_places_by_prime (σ : L ≃ₐ[ℚ] L) (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    ∑ p ∈ galois_prime_places σ S, Real.log (p.1.P : ℕ) / Module.finrank ℚ L * f p.1.P =
      ∑ P ∈ S, galois_prime_weight L σ (P : ℕ) * Real.log (P : ℕ) * f P := by
  classical
  have hd : (Module.finrank ℚ L : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne'
  rw [← Finset.sum_fiberwise_of_maps_to (s := galois_prime_places σ S) (t := S) (g := fun p : PadicComplexValuation L => p.1.P)
    (fun p hp => ((mem_galois_prime_places σ S p).1 hp).1)]
  beta_reduce
  refine Finset.sum_congr rfl fun P h_loc_14536 => ?_
  rw [Finset.sum_congr rfl (g := fun _ => Real.log (P : ℕ) / Module.finrank ℚ L * f P)
    (fun p hp => by rw [(Finset.mem_filter.1 hp).2]), Finset.sum_const, nsmul_eq_mul]
  by_cases hP : Num_100 L P
  · rw [card_places_over_prime_eq_subtype (galois_prime_places σ S) P hP (fun ι => ∀ x : 𝓞 L, ι (σ • x) = ι x ^ (P : ℕ))
      (fun ι => by rw [mem_galois_prime_places]; exact and_iff_right h_loc_14536)]
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    have hF : galois_prime_weight L σ (P : ℕ) =
        (Nat.card {ι : 𝓞 L →+* prime_field_alg_closure P // ∀ x : 𝓞 L, ι (σ • x) = ι x ^ (P : ℕ)} : ℝ) /
          Module.finrank ℚ L :=
      com_125.frobenius_density_eq_embedding_ratio (L := L) hP σ
    rw [hF]
    field_simp
  · have h0 : galois_prime_weight L σ (P : ℕ) = 0 := by
      unfold galois_prime_weight
      rw [if_neg]
      rintro ⟨_, h⟩
      exact hP h
    rw [card_places_outside_window_eq_zero (galois_prime_places σ S) P hP, h0]
    simp

open Classical in
theorem sum_over_prime_window (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    ∑ p ∈ places_above_primes (L := L) S, Real.log (p.1.P : ℕ) / Module.finrank ℚ L * f p.1.P =
      ∑ P ∈ S.filter (fun P => Num_100 L P), Real.log (P : ℕ) * f P := by
  have hd : (Module.finrank ℚ L : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne'
  rw [← Finset.sum_fiberwise_of_maps_to (s := places_above_primes (L := L) S) (t := S) (g := fun p : PadicComplexValuation L => p.1.P)
    (fun p hp => (mem_prime_valuation_set S p).1 hp), Finset.sum_filter]
  beta_reduce
  refine Finset.sum_congr rfl fun P h_loc_14536 => ?_
  rw [Finset.sum_congr rfl (g := fun _ => Real.log (P : ℕ) / Module.finrank ℚ L * f P)
    (fun p hp => by rw [(Finset.mem_filter.1 hp).2]), Finset.sum_const, nsmul_eq_mul]
  by_cases hP : Num_100 L P
  · rw [card_places_over_prime_eq_subtype (places_above_primes S) P hP (fun _ => True)
      (fun ι => by rw [mem_prime_valuation_set]; exact iff_true_intro h_loc_14536),
      Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial), card_residue_homs_eq_finrank P hP, if_pos hP]
    field_simp
  · rw [card_places_outside_window_eq_zero (places_above_primes S) P hP, if_neg hP]
    simp

end com_125.Field.Quantitative_1
