import P.FiniteListCondition_M08194

namespace w_arith.E.PrimeListAlgorithms.InseparableResidueComparison
open Ari_102
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

theorem le_sum_of_mem_1 : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (le_sum_of_mem_1 l x hx).trans (Nat.le_add_left _ _)

theorem list_sum_map_mono {α : Type} (c b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, c a ≤ b a) → (l.map c).sum ≤ (l.map b).sum
  | [], _ => le_rfl
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (list_sum_map_mono c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

theorem sum_map_flat_map_le {α β : Type} (g : α → List β) (c : β → ℕ) (b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, ((g a).map c).sum ≤ b a) → ((l.flatMap g).map c).sum ≤ (l.map b).sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (sum_map_flat_map_le g c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

theorem prime_residue_list_bound : finset_list_condition := by
  intro hW hS hM hR hQ T s m h
  have hk : T.k ≤ m := h.k
  have h_mem_2054 : ∀ r ∈ T.rules, (up T s true r.S).box_parametrization_principle (EtaleSolution.AffineRelationSystem T m) := fun r hr =>
    (hM T s m h r.z r.T r.θ (h.wf.rule r hr).1).mono fun _ ha => ha.1
  have h_mem_790 : ∀ r ∈ T.rules, (up T s false (r.K T.o)).box_parametrization_principle (EtaleSolution.AffineRelationSystem T m) := fun r hr =>
    (hS T s m h _ (h.wf.rule r hr).2.1).mono fun _ ha => ha.1
  have h_mem_996 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, (up T s false f.P).box_parametrization_principle (EtaleSolution.AffineRelationSystem T m) := fun r hr f hf =>
    (hS T s m h _ ((hR T h.wf r hr).2 f hf).1).mono fun _ ha => ha.1
  have h_mem_1546 : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      (up T s true (.atom (.t r.z {f.ϖ} r.θ))).box_parametrization_principle (EtaleSolution.AffineRelationSystem T m) := fun r hr f hf =>
    (hM T s m h r.z {f.ϖ} r.θ ((hQ T h.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2).mono fun _ ha => ha.1
  have szp_100 : ∀ x ∈ differential_membership_iff T s, x.box_parametrization_principle (EtaleSolution.AffineRelationSystem T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h_mem_2054 r hr
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h_mem_2054 r hr, h_mem_790 r hr⟩
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h_mem_2054 r hr, h_mem_996 r hr f hf⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h_mem_2054 r hr, h_mem_1546 r hr f hf⟩
    · simp at hx
  set c := 7 * m ^ 2
  have height_linear_forms_le : ∀ (b : Bool) x, matrix_list_prod_bound (up T s b x) ≤ c * matrix_list_prod_bound x := fun b x => hW T s m h b x
  have h_loc_17530 : ∀ r ∈ T.rules,
      ((up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
        [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          matrix_list_prod_bound).sum ≤ c * (3 * matrix_list_prod_bound (r.K T.o)) := by
    intro r hr
    have hS1 : matrix_list_prod_bound (up T s true r.S) ≤ c := by simpa [WeightedFiniteSupport.S, matrix_list_prod_bound] using height_linear_forms_le true r.S
    have hK := height_linear_forms_le false (r.K T.o)
    have mat_106 : ((r.pl.flatMap fun f =>
        [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          matrix_list_prod_bound).sum ≤ (r.pl.map fun f => c * (matrix_list_prod_bound f.P + 1 + 1 + 1)).sum := by
      refine sum_map_flat_map_le _ _ _ r.pl fun f _ => ?_
      have h1 := height_linear_forms_le false f.P
      have h2 : matrix_list_prod_bound (up T s true (.atom (.t r.z {f.ϖ} r.θ))) ≤ c := by simpa [matrix_list_prod_bound] using height_linear_forms_le true (.atom (.t r.z {f.ϖ} r.θ))
      show matrix_list_prod_bound (up T s true r.S) + matrix_list_prod_bound (up T s false f.P) +
        (matrix_list_prod_bound (up T s true r.S) + matrix_list_prod_bound (up T s true (.atom (.t r.z {f.ϖ} r.θ))) + 0) ≤ _
      nlinarith
    have log_height_le_of_size_bound := (hR T h.wf r hr).1
    have htwo : (r.pl.map fun f => matrix_list_prod_bound f.P + 1 + 1 + 1).sum ≤ (r.pl.map fun f => 2 * (matrix_list_prod_bound f.P + 1)).sum :=
      list_sum_map_mono _ _ r.pl fun f _ => by
        have := Ari_102.Pri_101.prime_power_bound_condition.one_le_list_prod_bound f.P
        omega
    rw [List.sum_map_mul_left] at mat_106 htwo
    have e1 := Nat.mul_le_mul_left c htwo
    have e2 : c * matrix_list_prod_bound (r.K T.o) = c + c * (r.pl.map fun f => matrix_list_prod_bound f.P + 1).sum := by rw [log_height_le_of_size_bound]; ring
    have e0 : matrix_list_prod_bound (up T s true r.S ⊓ up T s false (r.K T.o)) =
        matrix_list_prod_bound (up T s true r.S) + matrix_list_prod_bound (up T s false (r.K T.o)) := rfl
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e0]
    linarith
  have h_le_3987 : ((differential_membership_iff T s).map matrix_list_prod_bound).sum ≤ 35 * m ^ 3 := by
    have h1 := sum_map_flat_map_le _ matrix_list_prod_bound (fun r => c * (3 * matrix_list_prod_bound (r.K T.o))) T.rules h_loc_17530
    have h2 : (T.rules.map fun r => c * (3 * matrix_list_prod_bound (r.K T.o))).sum = c * 3 * (T.rules.map fun r => matrix_list_prod_bound (r.K T.o)).sum := by
      rw [← List.sum_map_mul_left]; simp [Nat.mul_assoc]
    have h3 := h.wf.size
    calc ((differential_membership_iff T s).map matrix_list_prod_bound).sum ≤ c * 3 * (T.rules.map fun r => matrix_list_prod_bound (r.K T.o)).sum := h2 ▸ h1
      _ ≤ 7 * m ^ 2 * 3 * m := Nat.mul_le_mul_left _ (h3.trans hk)
      _ ≤ 35 * m ^ 3 := by ring_nf; omega
  refine ⟨fun x hx => ⟨szp_100 x hx, (le_sum_of_mem_1 _ _ (List.mem_map_of_mem hx)).trans h_le_3987⟩, h_le_3987, ?_⟩
  intro r hr
  have mem : ∀ x, x ∈ (up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
      [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]) →
      x ∈ differential_membership_iff T s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨mem _ (List.mem_cons_self ..), mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun f hf => ⟨?_, ?_⟩⟩
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))

end w_arith.E.PrimeListAlgorithms.InseparableResidueComparison
