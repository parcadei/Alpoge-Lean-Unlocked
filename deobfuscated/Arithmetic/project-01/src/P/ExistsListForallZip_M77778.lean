module
public import P.ValuativeRankOneBounds_M72248

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

private theorem exists_list_forall_zip {α β : Type} (P : α → β → Prop) :
    ∀ l : List α, (∀ a ∈ l, ∃ b, P a b) →
      ∃ M : List β, M.length = l.length ∧ ∀ x ∈ l.zip M, P x.1 x.2
  | [], _ => ⟨[], rfl, by simp⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨M, hM, hP⟩ := exists_list_forall_zip P l fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    refine ⟨b :: M, by simp [hM], ?_⟩
    intro x hx
    rw [List.zip_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hb
    · exact hP x hx

private theorem eval_polynomial_part_sum_prod {n : ℕ}
    (log_height_add_le_of_finrank_le : ∀ p q : polynomial_part, (polynomial_part.add p q).exists_homogeneous_dot_product n = p.exists_homogeneous_dot_product n + q.exists_homogeneous_dot_product n)
    (commuting_matrix_polynomial_relation : ∀ l : List (polynomial_part × polynomial_part),
      (polynomial_part.weierstrass_sum_sub_coordinates l).exists_homogeneous_dot_product n = (l.map fun x => x.1.exists_homogeneous_dot_product n * x.2.exists_homogeneous_dot_product n).sum)
    (cs l₁ l₂ : List polynomial_part) (h : cs.length = l₁.length + l₂.length) :
    (polynomial_part.add (polynomial_part.weierstrass_sum_sub_coordinates ((cs.take l₁.length).zip l₁))
        (polynomial_part.weierstrass_sum_sub_coordinates ((cs.drop l₁.length).zip l₂))).exists_homogeneous_dot_product n =
      (polynomial_part.weierstrass_sum_sub_coordinates (cs.zip (l₁ ++ l₂))).exists_homogeneous_dot_product n := by
  have hz :
      cs.zip (l₁ ++ l₂) = (cs.take l₁.length).zip l₁ ++ (cs.drop l₁.length).zip l₂ := by
    conv_lhs => rw [← List.take_append_drop l₁.length cs]
    exact List.zip_append (by simp [h])
  rw [log_height_add_le_of_finrank_le, commuting_matrix_polynomial_relation, commuting_matrix_polynomial_relation, commuting_matrix_polynomial_relation, hz, List.map_append, List.sum_append]

private theorem check_polynomial_part_eq_true {m : ℕ} {f : MvPolynomial (Fin m) ℤ} {c : polynomial_part}
    (hc : ∀ t ∈ c, ∃ e ∈ f.support, ∀ i : Fin m, t.1.getD i 0 = e i) (ok : ℕ → Bool)
    (h_loc_2816 : ∀ v ∈ f.vars, ok v = true) : polynomial_part.check_polynomial_part m ok c = true := by
  simp only [polynomial_part.check_polynomial_part, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq]
  intro t ht i hi
  obtain ⟨e, he, hte⟩ := hc t ht
  by_cases h0 : e ⟨i, hi⟩ = 0
  · exact Or.inr ((hte ⟨i, hi⟩).trans h0)
  · exact Or.inl (h_loc_2816 ⟨i, hi⟩
      ((mem_vars_iff_mem_support _).2 ⟨e, he, Finsupp.mem_support_iff.2 h0⟩))

private theorem last_exponent_lt {n d : ℕ} {f : MvPolynomial (Fin (n + 1)) ℤ}
    {c : polynomial_part} (hc : ∀ t ∈ c, ∃ e ∈ f.support, ∀ i : Fin (n + 1), t.1.getD i 0 = e i)
    (hd : f.degreeOf (Fin.last n) < d) : ∀ t ∈ c, t.1.getD n 0 < d := by
  intro t ht
  obtain ⟨e, he, hte⟩ := hc t ht
  have h := hte (Fin.last n)
  rw [Fin.val_last] at h
  rw [h]
  exact lt_of_le_of_lt (monomial_le_degreeOf _ he) hd

private theorem boundary_flag_test_true {n : ℕ} (s : LeadingPolynomialData n) (sc : PolynomialLeadingData)
    (hs : sc.others = s.others.toList.map Fin.val) (v : Fin (n + 1)) (wed_100 : s.admissible_variable v) :
    sc.boundary_flag_coefficient_bound n v = true := by
  obtain ⟨hl, ho⟩ := wed_100
  have h_loc_21870 : (v : ℕ) ≠ n := fun h => hl (Fin.ext (by simp [h]))
  have hvo : (v : ℕ) ∉ sc.others := by
    rw [hs]
    simp only [List.mem_map, Finset.mem_toList, not_exists, not_and]
    intro x hx hxv
    exact ho x hx (Fin.ext (by simp [hxv]))
  simp [PolynomialLeadingData.boundary_flag_coefficient_bound, h_loc_21870, hvo]

private theorem boundary_flag_true {n : ℕ} (s : LeadingPolynomialData n) (sc : PolynomialLeadingData)
    (hs : sc.others = s.others.toList.map Fin.val) (v : Fin (n + 1)) (wed_100 : s.coordinate_integrality_condition v) :
    (sc.boundary_flag_coefficient_bound n v || v == n) = true := by
  by_cases h_ne_zero_17 : v = Fin.last n
  · subst h_ne_zero_17
    simp
  · rw [Bool.or_eq_true]
    exact Or.inl (boundary_flag_test_true s sc hs v ⟨h_ne_zero_17, wed_100⟩)

theorem intermediate_field_extension : field_coefficient_condition := by
  intro h_le_5282 exists_bounded_lattice_generators_1 h_loc_16015 n ρ finite_condition_of_radial_contraction hI
  obtain ⟨h_loc_4981, h_loc_22623⟩ := exists_bounded_lattice_generators_1 h_le_5282
  obtain ⟨log_height_add_le_of_finrank_le, hsub, hmul, ten_101, -, h_loc_8305, hpd, h_loc_8774, h_loc_22376, commuting_matrix_polynomial_relation, h_arg_9627, -, -, -⟩ := h_le_5282
  rw [List.map_append] at hI
  obtain ⟨s, Δ, hF, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, ⟨q₃, h_ne_zero_406⟩, ⟨h_loc_24714, h_loc_1882⟩, hmem, ⟨N, hcov⟩,
      hnot⟩ :=
    h_loc_16015 n (ρ.map (polynomial_part.exists_homogeneous_dot_product n)) (finite_condition_of_radial_contraction.map (polynomial_part.exists_homogeneous_dot_product n)) hI
  obtain ⟨exists_weighted_homogeneous_monic_relation, hlv, hrv, hrd, h_loc_17015, h_loc_21909, h_loc_17076, h_loc_9115⟩ := hF
  choose code h_arg_14600 h_arg_14043 using h_loc_4981
  have hls : ∀ p : polynomial_part, (polynomial_part.shift_polynomial_part n (List.ofFn s.auxiliary_graph_polynomial) p).exists_homogeneous_dot_product n =
      linear_substitution_1 s.auxiliary_graph_polynomial (p.exists_homogeneous_dot_product (n + 1)) := by
    intro p
    rw [h_loc_8774 n _ p (List.length_ofFn ..)]
    simp [linear_substitution_1]
  have hG : (polynomial_part.add (polynomial_part.mul (code (n + 1) s.leading)
      (polynomial_part.pow (polynomial_part.exists_complex_lattice_realization n) s.degree)) (code (n + 1) s.remainder)).exists_homogeneous_dot_product (n + 1) =
      s.augmented_integer_poly := by
    rw [log_height_add_le_of_finrank_le, hmul, ten_101, h_loc_8305 (n + 1) n n.lt_succ_self, h_arg_14600, h_arg_14600]
    rfl
  obtain ⟨E, hE⟩ : ∃ E : List polynomial_part,
      E = polynomial_part.add (polynomial_part.mul (code (n + 1) s.leading)
        (polynomial_part.pow (polynomial_part.exists_complex_lattice_realization n) s.degree)) (code (n + 1) s.remainder) ::
        ((s.others.toList.map Fin.val).zip
          (s.others.toList.map fun x => code (n + 1) (s.exists_cleared_numerator x))).map
          fun x => polynomial_part.fg_adjoin_and_is_transcendence_basis (polynomial_part.mul (code (n + 1) s.denominator) (polynomial_part.exists_complex_lattice_realization x.1))
            x.2 := ⟨_, rfl⟩
  have h_loc_1447 : E.map (polynomial_part.exists_homogeneous_dot_product (n + 1)) =
      s.augmented_integer_poly :: s.others.toList.map s.successor_variable := by
    rw [hE, List.map_cons, hG, List.zip_map', List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply, hsub, hmul, h_loc_8305 (n + 1) x (Nat.lt_succ_of_lt x.isLt), h_arg_14600,
      LeadingPolynomialData.successor_variable]
    rfl
  have hlo_136 : Ideal.span s.equations = Ideal.ofList (E.map (polynomial_part.exists_homogeneous_dot_product (n + 1))) := by
    rw [h_loc_1447]
    congr 1
    ext p
    simp [LeadingPolynomialData.equations]
  have h_mem_1426 : ∀ e ∈ E, e.exists_homogeneous_dot_product (n + 1) ∈ s.equations := by
    intro e he
    have h : e.exists_homogeneous_dot_product (n + 1) ∈ E.map (polynomial_part.exists_homogeneous_dot_product (n + 1)) := List.mem_map_of_mem he
    rw [h_loc_1447] at h
    simpa [LeadingPolynomialData.equations] using h
  obtain ⟨M, h_loc_3483, hM⟩ := exists_list_forall_zip (fun (f : polynomial_part) (cs : List polynomial_part) =>
      cs.length = E.length ∧
        (polynomial_part.weierstrass_sum_sub_coordinates (cs.zip E)).exists_homogeneous_dot_product (n + 1) =
          (polynomial_part.mul (code (n + 1) Δ) f).exists_homogeneous_dot_product (n + 1))
      (ρ.map (polynomial_part.trunc n)) (by
        intro f hf
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
        refine h_loc_22623 (n + 1) E _ ?_
        rw [← hlo_136, hmul, h_arg_14600, h_loc_22376]
        exact hmem _ (List.mem_map_of_mem hg))
  obtain ⟨IterateGrowthBounds, h_le_1259, hC⟩ := exists_list_forall_zip
      (fun (e : polynomial_part) (cf : List polynomial_part × List polynomial_part) =>
        cf.1.length = ρ.length ∧ cf.2.length = finite_condition_of_radial_contraction.length ∧
          (polynomial_part.mul (polynomial_part.pow (polynomial_part.shift_polynomial_part n (List.ofFn s.auxiliary_graph_polynomial)
              (code (n + 1) Δ)) N)
            (polynomial_part.pow (polynomial_part.shift_polynomial_part n (List.ofFn s.auxiliary_graph_polynomial) e) N)).exists_homogeneous_dot_product n =
          (polynomial_part.add (polynomial_part.weierstrass_sum_sub_coordinates (cf.1.zip ρ))
            (polynomial_part.weierstrass_sum_sub_coordinates (cf.2.zip finite_condition_of_radial_contraction))).exists_homogeneous_dot_product n)
      E (by
        intro e he
        obtain ⟨cs, hcs, h_arg_7256⟩ := h_loc_22623 n (ρ ++ finite_condition_of_radial_contraction)
          ((polynomial_part.mul (polynomial_part.pow (polynomial_part.shift_polynomial_part n (List.ofFn s.auxiliary_graph_polynomial)
              (code (n + 1) Δ)) N)
            (polynomial_part.pow (polynomial_part.shift_polynomial_part n (List.ofFn s.auxiliary_graph_polynomial) e) N)).exists_homogeneous_dot_product n) (by
            rw [hmul, ten_101, ten_101, hls, hls, h_arg_14600, List.map_append]
            exact hcov _ (h_mem_1426 e he))
        rw [List.length_append] at hcs
        refine ⟨(cs.take ρ.length, cs.drop ρ.length), by simp [hcs], by simp [hcs], ?_⟩
        rw [eval_polynomial_part_sum_prod (log_height_add_le_of_finrank_le n) (commuting_matrix_polynomial_relation n) cs ρ finite_condition_of_radial_contraction hcs, h_arg_7256])
  obtain ⟨sc, aev_102⟩ : ∃ sc : PolynomialLeadingData, sc = ⟨List.ofFn s.auxiliary_graph_polynomial,
      s.others.toList.map Fin.val, s.degree, code (n + 1) s.leading, code (n + 1) s.remainder,
      code (n + 1) s.denominator, s.others.toList.map fun x => code (n + 1) (s.exists_cleared_numerator x),
      code (n + 1) Δ, code (n + 1) s.discriminant,
      (code (n + 1) s.integer_coefficient_1, code (n + 1) s.integer_coefficient_2),
      (code (n + 1) q₁, code (n + 1) q₂, code (n + 1) q₃, code (n + 1) h_loc_24714), M, N, IterateGrowthBounds⟩ :=
    ⟨_, rfl⟩
  have h_loc_3491 : sc.equations n = E := by
    rw [aev_102, hE]
    rfl
  have h_loc_9310 : (sc.augmented_integer_poly n).exists_homogeneous_dot_product (n + 1) = s.augmented_integer_poly := by
    rw [aev_102]
    exact hG
  refine ⟨sc, ?_, ?_⟩
  swap
  · rw [aev_102]
    change (polynomial_part.shift_polynomial_part n (List.ofFn s.auxiliary_graph_polynomial) (code (n + 1) Δ)).exists_homogeneous_dot_product n ∉ _
    rw [hls, h_arg_14600, List.map_append]
    exact hnot
  rw [aev_102] at h_loc_3491 h_loc_9310 ⊢
  simp only [PolynomialLeadingData.check, h_loc_3491, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]
  refine ⟨List.length_ofFn .., List.Nodup.map Fin.val_injective (Finset.nodup_toList _), ?_,
    exists_weighted_homogeneous_monic_relation, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [h_loc_3483, List.length_map], ?_,
    h_le_1259, ?_⟩
  · rw [List.all_eq_true]
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact decide_eq_true y.isLt
  · exact check_polynomial_part_eq_true (h_arg_14043 _ _) _ fun v wed_100 =>
      boundary_flag_test_true s _ rfl v (hlv v wed_100)
  · exact check_polynomial_part_eq_true (h_arg_14043 _ _) _ fun v wed_100 =>
      boundary_flag_true s _ rfl v (hrv v wed_100)
  · rw [List.all_eq_true]
    intro t ht
    exact decide_eq_true (last_exponent_lt (h_arg_14043 _ _) hrd t ht)
  · exact check_polynomial_part_eq_true (h_arg_14043 _ _) _ fun v wed_100 =>
      boundary_flag_test_true s _ rfl v (h_loc_17015 v wed_100)
  · rw [List.all_eq_true]
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact check_polynomial_part_eq_true (h_arg_14043 _ _) _ fun v wed_100 =>
      boundary_flag_true s _ rfl v (h_loc_21909 x (Finset.mem_toList.1 hx) v wed_100)
  · exact check_polynomial_part_eq_true (h_arg_14043 _ _) _ fun v wed_100 =>
      boundary_flag_test_true s _ rfl v (h_loc_17076 v wed_100)
  · rw [h_arg_9627, log_height_add_le_of_finrank_le, hmul, hmul, hpd (n + 1) n n.lt_succ_self, h_loc_9310, h_arg_14600, h_arg_14600, h_arg_14600]
    exact h_loc_9115
  · rw [h_arg_9627, hmul, h_arg_14600, h_arg_14600, h_arg_14600]
    exact hq₁.symm
  · rw [h_arg_9627, hmul, h_arg_14600, h_arg_14600, h_arg_14600]
    exact hq₂.symm
  · rw [h_arg_9627, hmul, h_arg_14600, h_arg_14600, h_arg_14600]
    exact h_ne_zero_406.symm
  · rw [h_arg_9627, hmul, hmul, ten_101, hpd (n + 1) n n.lt_succ_self, h_loc_9310, h_arg_14600, h_arg_14600, h_arg_14600,
      List.length_map, Finset.length_toList]
    exact h_loc_1882.symm
  · rw [List.all_eq_true]
    intro x hx
    obtain ⟨h1, h2⟩ := hM x hx
    rw [Bool.and_eq_true, beq_iff_eq, h_arg_9627]
    exact ⟨h1, h2.symm⟩
  · rw [List.all_eq_true]
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hC x hx
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨h1, h2⟩, (h_arg_9627 _ _ _).2 h3⟩

end w_arith.AbelianHeights_1
