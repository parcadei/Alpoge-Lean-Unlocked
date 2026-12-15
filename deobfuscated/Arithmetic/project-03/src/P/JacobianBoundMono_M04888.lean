module
public import P.FgAdjoinAndIsTranscendenceBasis_M03602
import P.MemListsOfLength_M74322
import P.AbsCoeffRenameLe_M19233

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial PolynomialEvaluationMap

open Encodable in
private theorem exists_decoded_witness (hcomplete : polynomial_specialization_condition_44) (x : ℕ × List polynomial_part) :
    ∃ k : ℕ, check_polynomial_parts x.1 x.2 ((decode k).getD default) = true := by
  obtain ⟨c, hc⟩ := hcomplete x.1 x.2
  exact ⟨encode c, by simpa [encodek] using hc⟩

open Encodable in
private def complete_polynomial_list (hcomplete : polynomial_specialization_condition_44) (x : ℕ × List polynomial_part) : polynomial_parameter_1 :=
  (decode (Nat.find (exists_decoded_witness hcomplete x))).getD default

private theorem chosen_polynomial_witness_valid (hcomplete : polynomial_specialization_condition_44) (x : ℕ × List polynomial_part) :
    check_polynomial_parts x.1 x.2 (complete_polynomial_list hcomplete x) = true :=
  Nat.find_spec (exists_decoded_witness hcomplete x)

open Encodable in
private theorem computable_list_of_complete (hcomplete : polynomial_specialization_condition_44) (hcomp : polynomial_domain_condition_1) :
    Computable (complete_polynomial_list hcomplete) := by
  have hpred : ComputablePred fun p : (ℕ × List polynomial_part) × ℕ =>
      check_polynomial_parts p.1.1 p.1.2 ((decode p.2).getD default) = true :=
    ComputablePred.computable_iff.2 ⟨_, hcomp.1.comp (Computable.pair
      (Computable.fst.comp Computable.fst) (Computable.pair (Computable.snd.comp Computable.fst)
        (Computable.option_getD (Computable.decode.comp Computable.snd)
          (Computable.const default)))), rfl⟩
  exact Computable.option_getD (Computable.decode.comp (Computable.find hpred
    (exists_decoded_witness hcomplete))) (Computable.const default)

private def nat_function_iteration_bound (f : ℕ → ℕ) (N : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => max acc (f i)) N

private theorem le_running_max (f : ℕ → ℕ) : ∀ {N i : ℕ}, i < N → f i ≤ nat_function_iteration_bound f N
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, i, h => by
    change f i ≤ max (nat_function_iteration_bound f N) (f N)
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact (le_running_max f h).trans (le_max_left _ _)
    · exact le_max_right _ _

private theorem computable_bounded_operation {f : ℕ → ℕ → ℕ} {N : ℕ → ℕ} (hf : Computable₂ f)
    (hN : Computable N) : Computable fun s => nat_function_iteration_bound (f s) (N s) :=
  Computable.nat_rec hN (Computable.const 0)
    ((Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂)

private def polynomial_part_data (s i : ℕ) : ℕ × List polynomial_part := (indexed_polynomial_parts s).getD i default

private theorem list_operation_computable : Computable₂ polynomial_part_data :=
  ((Primrec.list_getD default).comp (list_map_primrec.comp Primrec.fst)
    Primrec.snd).to_comp.to₂

private def completeness_bound (hcomplete : polynomial_specialization_condition_44) (s : ℕ) : ℕ :=
  nat_function_iteration_bound (fun i => (complete_polynomial_list hcomplete (polynomial_part_data s i)).1.length) (indexed_polynomial_parts s).length

private def completeness_bound_1 (hcomplete : polynomial_specialization_condition_44) (s : ℕ) : ℕ :=
  nat_function_iteration_bound (fun i => list_degree_bound (polynomial_part_data s i).1 (complete_polynomial_list hcomplete (polynomial_part_data s i)))
    (indexed_polynomial_parts s).length + s + 1

private theorem polynomial_search_computable (hcomplete : polynomial_specialization_condition_44)
    (hcomp : polynomial_domain_condition_1) :
    Computable (completeness_bound hcomplete) := by
  have hf : Computable₂ fun s i => (complete_polynomial_list hcomplete (polynomial_part_data s i)).1.length :=
    (Computable.list_length.comp (Computable.fst.comp ((computable_list_of_complete hcomplete hcomp).comp
      list_operation_computable))).to₂
  have hN : Computable fun s => (indexed_polynomial_parts s).length :=
    Computable.list_length.comp list_map_primrec.to_comp
  exact computable_bounded_operation hf hN

private theorem polynomial_output_computable (hcomplete : polynomial_specialization_condition_44)
    (hcomp : polynomial_domain_condition_1) :
    Computable (completeness_bound_1 hcomplete) := by
  have hf : Computable₂ fun s i =>
      list_degree_bound (polynomial_part_data s i).1 (complete_polynomial_list hcomplete (polynomial_part_data s i)) :=
    (hcomp.2.comp (Computable.pair (Computable.fst.comp list_operation_computable)
      ((computable_list_of_complete hcomplete hcomp).comp list_operation_computable))).to₂
  have hN : Computable fun s => (indexed_polynomial_parts s).length :=
    Computable.list_length.comp list_map_primrec.to_comp
  have hmax := computable_bounded_operation hf hN
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hmax Computable.id)
    (Computable.const 1)

private theorem jacobian_bound_mono {α : Type} [Fintype α] [DecidableEq α] {V : JacobianSystem α}
    {s t : ℕ} (h : V.jacobian_level_condition s) (hst : s ≤ t) : V.jacobian_level_condition t := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hst' : (s : ℤ) ≤ t := by exact_mod_cast hst
  exact ⟨h1.trans hst, fun i => ⟨(h2 i).1.trans hst, fun a => ((h2 i).2 a).trans hst'⟩,
    h3.trans hst, fun a => (h4 a).trans hst'⟩

private def encode_polynomial_system {ι κ : Type} {n : ℕ} (eι : ι ≃ Fin n) {k : ℕ} (h_loc_24655 : κ ≃ Fin k)
    (ρ : κ → MvPolynomial ι ℤ) : List polynomial_part :=
  List.ofFn fun j => integer_polynomial_part (rename eι (ρ (h_loc_24655.symm j)))

private theorem get_polynomial_list_eq_rename {ι κ : Type} {n : ℕ} (eι : ι ≃ Fin n) {k : ℕ} (h_loc_24655 : κ ≃ Fin k)
    (ρ : κ → MvPolynomial ι ℤ) (j : Fin (encode_polynomial_system eι h_loc_24655 ρ).length) :
    ((encode_polynomial_system eι h_loc_24655 ρ).get j).exists_homogeneous_dot_product n =
      rename eι (ρ (h_loc_24655.symm (Fin.cast (by simp [encode_polynomial_system]) j))) := by
  have := List.get_ofFn (fun j => integer_polynomial_part (rename eι (ρ (h_loc_24655.symm j)))) j
  rw [show (encode_polynomial_system eι h_loc_24655 ρ).get j = _ from this, decode_encode_polynomial]
  rfl

private theorem encoded_system_mem_bounded_list {ι κ : Type} [Fintype ι] [Fintype κ]
    (eι : ι ≃ Fin (Fintype.card ι)) (h_loc_24655 : κ ≃ Fin (Fintype.card κ))
    (ρ : κ → MvPolynomial ι ℤ) {s : ℕ}
    (hρ : polynomial_system_size_condition ρ s) : (Fintype.card ι, encode_polynomial_system eι h_loc_24655 ρ) ∈ indexed_polynomial_parts s := by
  obtain ⟨hι, hκ, exists_weighted_homogeneous_monic_relation⟩ := hρ
  refine mem_bounded_system_list hι (by simpa [encode_polynomial_system] using hκ) ?_
  intro c hc
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hc
  refine encoded_polynomial_mem_bounded_list _ fun d hd => ⟨fun i => ?_, ?_⟩
  · exact ((monomial_le_degreeOf i hd).trans (degreeOf_le_totalDegree _ _)).trans
      ((totalDegree_rename_le _ _).trans (exists_weighted_homogeneous_monic_relation _).1)
  · exact abs_coeff_rename_le eι.injective (exists_weighted_homogeneous_monic_relation _).2 d

private def extend_tuple {α : Type} {L : ℕ} (d : α) (f : Fin L → α) (m : ℕ) (t : Fin m) : α :=
  if h : (t : ℕ) < L then f ⟨t, h⟩ else d

private theorem extend_fin_apply_lt {α : Type} {L : ℕ} (d : α) (f : Fin L → α) {m : ℕ} (t : Fin m)
    (h : (t : ℕ) < L) : extend_tuple d f m t = f ⟨t, h⟩ := by
  simp [extend_tuple, h]

private theorem extend_fin_apply_not_lt {α : Type} {L : ℕ} (d : α) (f : Fin L → α) {m : ℕ}
    (t : Fin m)
    (h : ¬(t : ℕ) < L) : extend_tuple d f m t = d := by
  simp [extend_tuple, h]

private theorem extend_fin_cast {α : Type} {L : ℕ} (d : α) (f : Fin L → α) {m : ℕ} (h_loc_4295 : L ≤ m)
    (t : Fin L) : extend_tuple d f m (Fin.castLE h_loc_4295 t) = f t := by
  simp [extend_tuple]

public theorem polynomial_parametrization :
    polynomial_parametrization_condition := by
  intro h_arg_7148 hcomplete hcomp
  refine ⟨completeness_bound hcomplete, completeness_bound_1 hcomplete, polynomial_search_computable hcomplete hcomp,
    polynomial_output_computable hcomplete hcomp, ?_⟩
  intro ι κ _ _ _ ρ s hρ
  set n := Fintype.card ι
  let eι : ι ≃ Fin n := Fintype.equivFin ι
  let h_loc_24655 : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  have hmem : (n, encode_polynomial_system eι h_loc_24655 ρ) ∈ indexed_polynomial_parts s := encoded_system_mem_bounded_list eι h_loc_24655 ρ hρ
  obtain ⟨i, hi, h_loc_13102⟩ :
      ∃ i < (indexed_polynomial_parts s).length, polynomial_part_data s i = (n, encode_polynomial_system eι h_loc_24655 ρ) := by
    obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.1 hmem
    exact ⟨i, hi, by rw [polynomial_part_data, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some, h]⟩
  set c := complete_polynomial_list hcomplete (n, encode_polynomial_system eι h_loc_24655 ρ) with hc
  have h_loc_13010 : check_polynomial_parts n (encode_polynomial_system eι h_loc_24655 ρ) c = true :=
    chosen_polynomial_witness_valid hcomplete (n, encode_polynomial_system eι h_loc_24655 ρ)
  have hlen : c.1.length ≤ completeness_bound hcomplete s := by
    have := le_running_max (fun i => (complete_polynomial_list hcomplete (polynomial_part_data s i)).1.length) hi
    simpa [completeness_bound, h_loc_13102] using this
  have hsize : list_degree_bound n c ≤ completeness_bound_1 hcomplete s := by
    have := le_running_max
      (fun i => list_degree_bound (polynomial_part_data s i).1 (complete_polynomial_list hcomplete (polynomial_part_data s i))) hi
    simp only [h_loc_13102] at this
    rw [← hc] at this
    unfold completeness_bound_1
    omega
  have hcard : Fintype.card (Option ι) + 1 ≤ completeness_bound_1 hcomplete s + 1 := by
    have := hρ.1
    simp only [Fintype.card_option]
    unfold completeness_bound_1
    omega
  obtain ⟨V, lam, hV, h_loc_13933, hcover⟩ := h_arg_7148 n (encode_polynomial_system eι h_loc_24655 ρ) c h_loc_13010
  let E : Fin (n + 1) ≃ Option ι := finSuccEquivLast.trans (Equiv.optionCongr eι.symm)
  have h_loc_15427 : ∀ l : Fin n, E (Fin.castSucc l) = some (eι.symm l) := fun l => by
    change Equiv.optionCongr eι.symm (finSuccEquivLast (Fin.castSucc l)) = _
    rw [finSuccEquivLast_castSucc]
    rfl
  have h_loc_977 : E (Fin.last n) = none := by
    change Equiv.optionCongr eι.symm (finSuccEquivLast (Fin.last n)) = _
    rw [finSuccEquivLast_last]
    rfl
  have h_loc_10327 : ((list_degree_bound n c : ℕ) : ℤ) ≤ completeness_bound_1 hcomplete s := by exact_mod_cast hsize
  refine ⟨extend_tuple (JacobianSystem.option_jacobian_system ι) (fun t => (V t).reindex_jacobian_system E) _,
    extend_tuple 0 (fun t l => lam t (eι l)) _, ?_, ?_, ?_⟩
  · intro t
    by_cases h : (t : ℕ) < c.1.length
    · rw [extend_fin_apply_lt _ _ _ h, extend_fin_apply_lt _ _ _ h]
      obtain ⟨h1, h2, h3⟩ := hV ⟨t, h⟩
      exact ⟨(V _).separating_integral_element_reindex E h1,
        jacobian_bound_mono ((V _).jacobian_level_reindex E h2) hsize, fun l => (h3 _).trans h_loc_10327⟩
    · rw [extend_fin_apply_not_lt _ _ _ h, extend_fin_apply_not_lt _ _ _ h]
      refine ⟨JacobianSystem.canonical_system_separating_integral_element ι,
        JacobianSystem.canonical_system_jacobian_level ι ?_, fun l => by simp⟩
      simpa using hcard
  · intro t j
    by_cases h : (t : ℕ) < c.1.length
    · rw [extend_fin_apply_lt _ _ _ h]
      have hj := h_loc_13933 ⟨t, h⟩ (Fin.cast (by simp [encode_polynomial_system]) (h_loc_24655 j))
      have h_loc_25116 := (V ⟨t, h⟩).rename_mem_span_equations E hj
      have exists_mvpolynomial_of_bivariate : rename E ((V ⟨t, h⟩).Δ * rename Fin.castSucc
          (((encode_polynomial_system eι h_loc_24655 ρ).get (Fin.cast (by simp [encode_polynomial_system]) (h_loc_24655 j))).exists_homogeneous_dot_product n)) =
          ((V ⟨t, h⟩).reindex_jacobian_system E).Δ * rename some (ρ j) := by
        rw [get_polynomial_list_eq_rename, map_mul]
        congr 1
        rw [rename_rename, rename_rename]
        simp only [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
        have h_loc_24996 : (⇑E ∘ Fin.castSucc) ∘ ⇑eι = some := by
          funext l
          simp [h_loc_15427, eι]
        rw [h_loc_24996]
      rwa [exists_mvpolynomial_of_bivariate] at h_loc_25116
    · rw [extend_fin_apply_not_lt _ _ _ h]
      simp [JacobianSystem.option_jacobian_system]
  · intro K _ _ x hx
    have hx' : ∀ j : Fin (encode_polynomial_system eι h_loc_24655 ρ).length,
        aeval (x ∘ eι.symm) (((encode_polynomial_system eι h_loc_24655 ρ).get j).exists_homogeneous_dot_product n) = 0 := by
      intro j
      rw [get_polynomial_list_eq_rename, aeval_rename]
      have : (x ∘ eι.symm) ∘ eι = x := by funext l; simp
      rw [this]
      exact hx _
    obtain ⟨t₀, h1, h2⟩ := hcover K (x ∘ eι.symm) hx'
    have exists_ad_nilpotent_eigenvector_of_row_pairings : (fun o : Option ι => o.elim (∑ l, ((lam t₀ (eι l) : ℤ) : K) * x l) x) ∘ E =
        Fin.lastCases (∑ l, (lam t₀ l : K) * (x ∘ eι.symm) l) (x ∘ eι.symm) := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Function.comp_apply, h_loc_977, Option.elim_none, Fin.lastCases_last]
        rw [← Equiv.sum_comp eι.symm]
        simp
      · simp [h_loc_15427]
    refine ⟨Fin.castLE hlen t₀, ?_, ?_⟩
    · rw [extend_fin_cast _ _ hlen, extend_fin_cast _ _ hlen]
      rintro ⟨_, hi⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hi
      have := (V t₀).reindex_equation_eq_rename E ⟨y, hy⟩
      simp only [Equiv.coe_toEmbedding] at this ⊢
      rw [this, aeval_rename, exists_ad_nilpotent_eigenvector_of_row_pairings]
      exact h1 _
    · rw [extend_fin_cast _ _ hlen, extend_fin_cast _ _ hlen]
      change aeval _ (rename E (V t₀).Δ) ≠ 0
      rw [aeval_rename, exists_ad_nilpotent_eigenvector_of_row_pairings]
      exact h2

end w_arith.AbelianHeights_1
