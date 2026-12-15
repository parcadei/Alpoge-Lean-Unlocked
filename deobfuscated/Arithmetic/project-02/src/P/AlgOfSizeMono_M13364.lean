module
public import P.UltrafilterBoxFamily_M11172

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
namespace valuation_tuple_compatibility
open MvPolynomial w_arith.V.EffectiveForm_1

private theorem bounded_rename_of_le {g : ℕ} {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {P : MvPolynomial σ ℤ}
    (h : Bounded_1 g P) : Bounded_1 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa [coeff_rename_mapDomain f hf] using h.2

private theorem degree_coeff_bound_variable {g : ℕ} {σ : Type} (i : σ) (hg : 1 ≤ g) : Bounded_1 g (X i : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_X]; exact hg, by rw [support_X]; simp [Nat.one_le_two_pow]⟩

private theorem bounded_of_variable_or_constant {g : ℕ} {σ : Type} : Bounded_1 g (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp [Nat.one_le_two_pow]⟩

private theorem mv_polynomial_bounded_mono_1 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem lt_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (by omega : b < b + 2) ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem le_iterate_of_growth {G : ℕ → ℕ} (hG : Num_100 G) : ∀ n b, n + b ≤ G^[n] b
  | 0, b => by simp
  | n + 1, b => by
    rw [Function.iterate_succ_apply]
    have := le_iterate_of_growth hG n (G b)
    have := lt_prime_power_window hG b
    omega

private theorem maj_100 {G : ℕ → ℕ} (hG : Num_100 G) {n m : ℕ} (h : n ≤ m) (b : ℕ) : G^[n] b ≤ G^[m] b :=
  Function.monotone_iterate_of_id_le (fun x => (lt_prime_power_window hG x).le) h b

private theorem iterate_le_majorant {G G' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') {n : ℕ} (hn : n ≤ 99) (b : ℕ) :
    G^[n] b ≤ G' b := by
  have h := blo_104.2 b
  rw [Function.iterate_one] at h
  refine le_trans (maj_100 blo_104.1 ?_ b) h
  have := le_iterate_of_growth blo_104.1 99 b
  omega

private theorem aeval_aeval_sum_constants {γ k K : Type} [Field k] [Field K] [Algebra k K] {c : γ → k} {r : ℕ}
    (x : Fin (r + 1) → K) (q : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ) :
    aeval x (aeval (Sum.elim (fun j => C (c j)) X) q) = aeval (Sum.elim (fun j => algebraMap k K (c j)) x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

variable {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.GeneratingPointData o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

theorem alg_111 {τ R : Type} [CommRing R] {y : τ → R} {x : R} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, mv_polynomial_bounded_mono_1 h hb, he⟩

def chart_indexed_field (hΦ : Φ.homogeneous_chart_data g c U T) : FinitelyIndexedField where
  K := K
  τ := U ⊕ T
  y := combine_selected_coordinates c U ξ T
  indep := hΦ.2.2.2.2.1

theorem alg_of_size_of_bounded_root (hΦ : Φ.homogeneous_chart_data g c U T) (j : γ) :
    Alg_102 g (combine_selected_coordinates c U ξ T) (algebraMap k K (c j)) := by
  obtain ⟨H, h0, hb, he⟩ := hΦ.2.2.2.2.2.1 j
  have hf : Function.Injective (Option.map (Sum.inl : U → U ⊕ T)) := Option.map_injective Sum.inl_injective
  refine ⟨rename (Option.map Sum.inl) H, fun h => h0 (rename_injective _ hf (by simpa using h)),
    bounded_rename_of_le hf hb, ?_⟩
  have hc : (fun o : Option (U ⊕ T) => o.elim (algebraMap k K (c j)) (combine_selected_coordinates c U ξ T)) ∘ Option.map Sum.inl =
      algebraMap k K ∘ fun o : Option U => o.elim (c j) fun j : U => c j := by
    funext o; cases o <;> rfl
  rw [aeval_rename, hc, aeval_algebraMap_apply, he, map_zero]

theorem alg_of_size_selected_ratio {G : ℕ → ℕ} (hT : GrowthDualityHypotheses G) (hΦ : Φ.homogeneous_chart_data g c U T) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (l : Fin (r + 1)) : Alg_102 (G g) (combine_selected_coordinates c U ξ T) (ξ l / ξ b) := by
  have hg : 1 ≤ g := by have := hΦ.2.1; omega
  have hq : Quo_100 g ξ (ξ l / ξ b) :=
    ⟨X l, X b, degree_coeff_bound_variable l hg, degree_coeff_bound_variable b hg, by rw [aeval_X]; exact hb, by rw [aeval_X, aeval_X, mul_div_cancel₀ _ hb]⟩
  exact (hT.1.2.1 (chart_indexed_field hΦ) g (Fin (r + 1))).1 ξ (ξ l / ξ b) (fun l => (hΦ.2.2.2.2.2.2 l).1) hq

theorem alg_of_size_normalized_eval {G : ℕ → ℕ} (hT : GrowthDualityHypotheses G) (hG : Num_100 G) (hΦ : Φ.homogeneous_chart_data g c U T) {b : Fin (r + 1)}
    (hb : ξ b ≠ 0) {p : MvPolynomial (Fin (r + 1)) k} (hp : mv_polynomial_parameter_condition g c p) :
    Alg_102 (G (G g)) (combine_selected_coordinates c U ξ T) (aeval (fun l => ξ l / ξ b) p) := by
  obtain ⟨q, hq, rfl⟩ := hp
  have hle : g ≤ G g := (lt_prime_power_window hG g).le
  rw [aeval_aeval_sum_constants]
  set w : γ ⊕ Fin (r + 1) → K := Sum.elim (fun j => algebraMap k K (c j)) fun l => ξ l / ξ b
  have hw : Quo_100 (G g) w (aeval w q) :=
    ⟨q, 1, mv_polynomial_bounded_mono_1 hle hq, bounded_of_variable_or_constant, by rw [map_one]; exact one_ne_zero, by rw [map_one, one_mul]⟩
  refine (hT.1.2.1 (chart_indexed_field hΦ) (G g) (γ ⊕ Fin (r + 1))).1 w _ ?_ hw
  rintro (j | l)
  · exact alg_111 hle (alg_of_size_of_bounded_root hΦ j)
  · exact alg_of_size_selected_ratio hT hΦ hb l

theorem iterate_le_of_theta_locus_1 {G G' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') (g : ℕ) : G (G g) ≤ G' g :=
  iterate_le_majorant blo_104 (n := 2) (by omega) g

theorem iterate_le_size_add_mul {G G' G'' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') (hJ' : theta_locus_at 1 G' G'') (g : ℕ) :
    G'^[9] g ≤ G'' g ∧ G (G'^[9] g) ≤ G'' g := by
  refine ⟨iterate_le_majorant hJ' (by omega) g, le_trans ?_ (iterate_le_majorant hJ' (n := 10) (by omega) g)⟩
  rw [Function.iterate_succ_apply']
  exact (iterate_le_majorant blo_104 (n := 1) (by omega) _)

end valuation_tuple_compatibility
end Corollaries_1.LogCotangent_1
