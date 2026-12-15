import P.ExistsCountableCompatibleExtension_M08416

noncomputable section
namespace w_arith.Flat
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.AllDegreesForm_1

namespace compatible_extension_ideal_condition

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type}

theorem map_eval_int {A B σ : Type} [CommRing A] [CommRing B] (k : A →+* B) (g : σ → A)
    (f : MvPolynomial σ ℤ) : k (eval₂ (Int.castRingHom A) g f) = eval₂ (Int.castRingHom B) (k ∘ g) f := by
  rw [eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem universal_witt_coeff (l : ι) (j : ℕ) :
    (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l).coeff j = if h : j < n then X ⟨(l, j), h⟩ else 0 := rfl

theorem eval_witt_variable_1 {S : Type} [CommRing S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (z : WittCoordinateLift p ι S) (v : RelationTerm fun _ : ι => n) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) z (X v) = (z v.1.1).coeff v.1.2 := by
  simp [ev]

theorem symbol_coeff_specialization (z : ι → witt_vector_ring p) (f : MvPolynomial ι ℤ) {j : ℕ} (hj : j < n) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) z ((symbol p n f).coeff j) = (aeval z f).coeff j := by
  have h1 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) z ((symbol p n f).coeff j) =
      (WittVector.map (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) z).toRingHom (symbol p n f)).coeff j :=
    (WittVector.map_coeff _ _ _).symm
  have key : ∀ w : witt_vector_ring p, w.coeff j = (WittVector.truncate (p := p) n w).coeff ⟨j, hj⟩ := fun w =>
    (WittVector.coeff_truncate w ⟨j, hj⟩).symm
  rw [h1, key, key (aeval z f), symbol, map_eval_int, map_eval_int, aeval_def, algebraMap_int_eq,
    map_eval_int]
  congr 2
  funext l
  ext i
  simp only [Function.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, universal_witt_coeff, dif_pos i.2]
  exact eval_witt_variable_1 z ⟨(l, i), i.2⟩

theorem padic_support_coefficient_identity (f : MvPolynomial ι ℤ) : padic_polynomial_hom p n f =
    eval₂ (Int.castRingHom _) (fun l => (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l).coeff 0 ^ p ^ (n - 1)) f := by
  rw [padic_polynomial_hom, disjoint_average_norm_dist_bounds, aeval_def, eval₂_map]
  congr 1

theorem padic_eval_eq_frobenius (hn : 0 < n) (z : ι → witt_vector_ring p) (f : MvPolynomial ι ℤ) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) z (padic_polynomial_hom p n f) = (aeval z f).coeff 0 ^ p ^ (n - 1) := by
  haveI : CharP (PrimeLocalAnalysis.padic_matrix_set_transform p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeLocalAnalysis.padic_matrix_set_transform p)).injective p
  have h1 : (aeval z f).coeff 0 ^ p ^ (n - 1) =
      iterateFrobenius (PrimeLocalAnalysis.padic_matrix_set_transform p) p (n - 1) (WittVector.constantCoeff (aeval z f)) := by
    rw [iterateFrobenius_def]
    rfl
  have h2 := map_eval_int (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) z).toRingHom
    (fun l => (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l).coeff 0 ^ p ^ (n - 1)) f
  rw [h1, padic_support_coefficient_identity, aeval_def, algebraMap_int_eq, map_eval_int, map_eval_int]
  refine h2.trans ?_
  congr 1
  funext l
  change ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) z ((exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l).coeff 0 ^ p ^ (n - 1)) =
    iterateFrobenius (PrimeLocalAnalysis.padic_matrix_set_transform p) p (n - 1) ((z l).coeff 0)
  rw [map_pow, universal_witt_coeff, dif_pos hn, iterateFrobenius_def]
  exact congrArg (· ^ p ^ (n - 1)) (eval_witt_variable_1 z ⟨(l, 0), hn⟩)

theorem padic_polynomial_eval_eq_zero {κ : Type} {k : ℕ} {ρ : κ → MvPolynomial ι ℤ} (z : ι → witt_vector_ring p) (hz : ∀ i, aeval z (ρ i) = 0)
    {P : NormalizedMomentBounds p n ι} (hP : P ∈ witt_coordinate_span_1 p n k ρ) : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) z P = 0 := by
  have hle : witt_coordinate_span_1 p n k ρ ≤ LinearMap.ker (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) z).toLinearMap := by
    rw [witt_coordinate_span_1]
    refine Submodule.mul_le.2 fun a ha b _ => ?_
    rw [associated_submodule_2, Submodule.mem_map] at ha
    obtain ⟨G, hG, rfl⟩ := ha
    rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_mul, AlgHom.toLinearMap_apply]
    have hcomp : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) z (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n)
        (fun i => symbol p n (ρ i)) G) = aeval (fun _ => (0 : PrimeLocalAnalysis.padic_matrix_set_transform p)) G := by
      rw [ev, ← AlgHom.comp_apply, ev, comp_aeval]
      congr 2
      funext v
      exact (symbol_coeff_specialization (n := n) (j := v.1.2) z (ρ v.1.1) v.2).trans (by rw [hz, WittVector.zero_coeff])
    rw [hcomp, aeval_zero', Algebra.algebraMap_self, RingHom.id_apply]
    have h0 : constantCoeff G = 0 := by
      rw [constantCoeff_eq]
      by_contra h
      have hs := ((mem_restrictSupport_iff _).1 hG.1) (mem_support_iff.2 h)
      simp [finrank_adjoin_le_card_of_galois_labels] at hs
      exact absurd hs (by norm_num)
    rw [h0, zero_mul]
  exact hle hP

theorem padic_eval_restrict_inl {Φ Ψ : Type} (z' : Ext ι Φ Ψ → witt_vector_ring p) (P : NormalizedMomentBounds p n ι) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ => n) z' (exists_countable_compatible_extension p n P) = ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) (fun l => z' (.inl l)) P := by
  have h : (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ => n) z').comp
      (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) fun l => exists_universal_support_polynomial p (fun _ : Ext ι Φ Ψ => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inl l)) =
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) fun l => z' (.inl l) := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply, eval_witt_variable_1, universal_witt_coeff, dif_pos v.2, eval_witt_variable_1]
    exact eval_witt_variable_1 z' _
  exact AlgHom.congr_fun h P

end compatible_extension_ideal_condition

theorem dedekind_ideal_condition_17 : compatible_extension_ideal_condition := by
  intro p _ n k ι κ ρ z hn
  exact ⟨fun f => compatible_extension_ideal_condition.padic_eval_eq_frobenius hn z f, fun f j hj => compatible_extension_ideal_condition.symbol_coeff_specialization z f hj,
    fun hz P hP => compatible_extension_ideal_condition.padic_polynomial_eval_eq_zero z hz hP, fun Φ Ψ z' P => compatible_extension_ideal_condition.padic_eval_restrict_inl z' P⟩

end w_arith.Flat
