module
public import P.FgAdjoinAndIsTranscendenceBasis_M03602
public import P.PrimrecSndOfDenumerable_M43900

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open polynomial_part IntegerNaturalCast

private theorem primrec_discriminant_aux : Primrec PolynomialLeadingData.leading_data_list_equiv :=
  Primrec.of_equiv (e := PolynomialLeadingData.leading_data_list_equiv)

private theorem primrec_leading_data_projection : Primrec fun s : PolynomialLeadingData => (PolynomialLeadingData.leading_data_list_equiv s).2.2 :=
  Primrec.snd.comp (Primrec.snd.comp primrec_discriminant_aux)

private theorem primrec_auxiliary_graph_polynomial : Primrec PolynomialLeadingData.auxiliary_graph_polynomial :=
  (Primrec.fst.comp primrec_discriminant_aux).of_eq fun _ => rfl

private theorem primrec_leading_data_others : Primrec PolynomialLeadingData.others :=
  (Primrec.fst.comp (Primrec.snd.comp primrec_discriminant_aux)).of_eq fun _ => rfl

private theorem primrec_degree : Primrec PolynomialLeadingData.degree :=
  ((primrec_id_of_encode_eq _ _ fun _ => rfl).comp (primcomputable_first_projection.comp
    (primrec_leading_data_projection))).of_eq fun _ => rfl

private theorem primrec_leading_coefficient : Primrec PolynomialLeadingData.leading :=
  ((primrec_id_of_encode_eq _ _ fun _ => rfl).comp (primcomputable_first_projection.comp
    (primrec_snd_of_denumerable.comp (primrec_leading_data_projection)))).of_eq fun _ => rfl

private theorem primrec_remainder : Primrec PolynomialLeadingData.remainder :=
  ((primrec_id_of_encode_eq _ _ fun _ => rfl).comp (primcomputable_first_projection.comp
    (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp
    (primrec_leading_data_projection))))).of_eq fun _ => rfl

private theorem primrec_denominator : Primrec PolynomialLeadingData.denominator :=
  ((primrec_id_of_encode_eq _ _ fun _ => rfl).comp (primcomputable_first_projection.comp
    (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp
    (primrec_leading_data_projection)))))).of_eq fun _ => rfl

private theorem primrec_polynomial_data : Primrec PolynomialLeadingData.polynomial_parts :=
  ((primrec_id_of_encode_eq _ _ fun _ => rfl).comp (primcomputable_first_projection.comp
    (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp
    (primrec_snd_of_denumerable.comp (primrec_leading_data_projection))))))).of_eq fun _ => rfl

private theorem primrec_delta : Primrec PolynomialLeadingData.delta :=
  ((primrec_id_of_encode_eq _ _ fun _ => rfl).comp (primcomputable_first_projection.comp
    (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp
    (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp
    (primrec_leading_data_projection)))))))).of_eq fun _ => rfl

private theorem primrec_discriminant : Primrec PolynomialLeadingData.discriminant :=
  ((primrec_id_of_encode_eq _ _ fun _ => rfl).comp (primcomputable_first_projection.comp
    (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp
    (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp
    (primrec_leading_data_projection))))))))).of_eq fun _ => rfl

private theorem primrec_power_basis_root : Primrec PolynomialLeadingData.exists_integer_of_power_basis_exists_root :=
  ((primrec_id_of_encode_eq _ _ fun _ => rfl).comp (primcomputable_first_projection.comp
    (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp
    (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp
    (primrec_snd_of_denumerable.comp (primrec_leading_data_projection)))))))))).of_eq fun _ => rfl

private theorem primrec_intermediate_field_of_pair : Primrec PolynomialLeadingData.intermediate_field_of_pair :=
  ((primrec_id_of_encode_eq _ _ fun _ => rfl).comp (primcomputable_first_projection.comp
    (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp
    (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp
    (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp
    (primrec_leading_data_projection))))))))))).of_eq fun _ => rfl

private theorem primrec_membership : Primrec PolynomialLeadingData.membership :=
  ((primrec_id_of_encode_eq _ _ fun _ => rfl).comp (primcomputable_first_projection.comp
    (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp
    (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp
    (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp
    (primrec_leading_data_projection)))))))))))).of_eq fun _ => rfl

private theorem primrec_degree_bound_1 : Primrec PolynomialLeadingData.degree_bound_6 :=
  ((primrec_id_of_encode_eq _ _ fun _ => rfl).comp (primcomputable_first_projection.comp
    (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp
    (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp
    (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp
    (primrec_snd_of_denumerable.comp (primrec_leading_data_projection))))))))))))).of_eq fun _ => rfl

private theorem primrec_cover : Primrec PolynomialLeadingData.cover :=
  ((primrec_id_of_encode_eq _ _ fun _ => rfl).comp (primrec_snd_of_denumerable.comp
    (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp
    (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp
    (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp (primrec_snd_of_denumerable.comp
    (primrec_snd_of_denumerable.comp (primrec_leading_data_projection))))))))))))).of_eq fun _ => rfl

private theorem boundary_flag_eq_not_contains (n : ℕ) (s : PolynomialLeadingData) :
    s.boundary_flag_coefficient_bound n = fun i => !((n :: s.others).contains i) := by
  funext i
  by_cases hi : i = n <;> simp [PolynomialLeadingData.boundary_flag_coefficient_bound, hi]

private theorem boundary_flag_or_eq_filter (n : ℕ) (s : PolynomialLeadingData) :
    (fun i => s.boundary_flag_coefficient_bound n i || i == n) =
      fun i => !((s.others.filter fun a => decide (¬ a = n)).contains i) := by
  funext i
  rw [Bool.eq_iff_iff]
  by_cases hi : i = n
  · subst hi
    simp [PolynomialLeadingData.boundary_flag_coefficient_bound]
  · simp [PolynomialLeadingData.boundary_flag_coefficient_bound, hi]

private theorem computable_boundary_check (h : polynomial_lifting_condition_16) {α : Type*} [Primcodable α]
    {N : α → ℕ} {S : α → PolynomialLeadingData} {F : α → polynomial_part} (hN : Computable N)
    (hS : Computable S) (hF : Computable F) :
    Computable fun a => check_polynomial_part (N a + 1) ((S a).boundary_flag_coefficient_bound (N a)) (F a) := by
  have hu := h.2.2.2.2.2.2.2.2.2.2.2.1
  refine (hu.comp ((Primrec.nat_add.to_comp.comp hN (Computable.const 1)).pair
    ((Primrec.list_cons.to_comp.comp hN
    (primrec_leading_data_others.to_comp.comp hS)).pair hF))).of_eq fun a => ?_
  simp only [boundary_flag_eq_not_contains]

private theorem computable_polynomial_part_check (h : polynomial_lifting_condition_16) {α : Type*} [Primcodable α]
    {N : α → ℕ} {S : α → PolynomialLeadingData} {F : α → polynomial_part} (hN : Computable N)
    (hS : Computable S) (hF : Computable F) :
    Computable fun a => check_polynomial_part (N a + 1) (fun i => (S a).boundary_flag_coefficient_bound (N a) i || i == N a) (F a) := by
  have hu := h.2.2.2.2.2.2.2.2.2.2.2.1
  have h_loc_2669 : Computable fun a => (S a).others.filter fun b => decide (¬ b = N a) :=
    (PrimrecRel.listFilter Primrec.eq.not).to_comp.comp (primrec_leading_data_others.to_comp.comp hS) hN
  refine (hu.comp ((Primrec.nat_add.to_comp.comp hN (Computable.const 1)).pair
    (h_loc_2669.pair hF))).of_eq fun a => ?_
  simp only [boundary_flag_or_eq_filter]

private theorem computable_augmented_integer_poly (h : polynomial_lifting_condition_16) :
    Computable fun p : ℕ × PolynomialLeadingData => p.2.augmented_integer_poly p.1 := by
  obtain ⟨log_height_add_le_of_finrank_le, -, hmul, ten_101, -, h_loc_8305, -⟩ := h
  exact log_height_add_le_of_finrank_le.comp (hmul.comp (primrec_leading_coefficient.to_comp.comp Computable.snd)
    (ten_101.comp (h_loc_8305.comp Computable.fst) (primrec_degree.to_comp.comp Computable.snd)))
    (primrec_remainder.to_comp.comp Computable.snd)

private theorem computable_polynomial_equation (h : polynomial_lifting_condition_16) :
    Computable fun p : ℕ × PolynomialLeadingData => p.2.equations p.1 := by
  have hG := computable_augmented_integer_poly h
  obtain ⟨log_height_add_le_of_finrank_le, hneg, hmul, -, -, h_loc_8305, -⟩ := h
  have hg : Computable₂ fun (p : ℕ × PolynomialLeadingData) (x : ℕ × polynomial_part) =>
      fg_adjoin_and_is_transcendence_basis (mul p.2.denominator (exists_complex_lattice_realization x.1)) x.2 :=
    log_height_add_le_of_finrank_le.comp (hmul.comp (primrec_denominator.to_comp.comp (Computable.snd.comp Computable.fst))
      (h_loc_8305.comp (Computable.fst.comp Computable.snd)))
      (hneg.comp (Computable.snd.comp Computable.snd))
  exact Primrec.list_cons.to_comp.comp hG (computable_list_map_1
    (primrec_list_zip.to_comp.comp (primrec_leading_data_others.to_comp.comp Computable.snd)
      (primrec_polynomial_data.to_comp.comp Computable.snd)) hg)

private theorem computable_leading_data_conditions (h : polynomial_lifting_condition_16) :
    Computable fun x : ℕ × PolynomialLeadingData × List polynomial_part × List polynomial_part =>
      (x.2.1.auxiliary_graph_polynomial.length == x.1 && decide x.2.1.others.Nodup &&
        x.2.1.others.all (· < x.1) && decide (0 < x.2.1.degree) &&
        x.2.1.polynomial_parts.length == x.2.1.others.length &&
        check_polynomial_part (x.1 + 1) (x.2.1.boundary_flag_coefficient_bound x.1) x.2.1.leading &&
        check_polynomial_part (x.1 + 1) (fun i => x.2.1.boundary_flag_coefficient_bound x.1 i || i == x.1) x.2.1.remainder &&
        x.2.1.remainder.all (fun t => t.1.getD x.1 0 < x.2.1.degree) &&
        check_polynomial_part (x.1 + 1) (x.2.1.boundary_flag_coefficient_bound x.1) x.2.1.denominator &&
        x.2.1.polynomial_parts.all (check_polynomial_part (x.1 + 1) fun i => x.2.1.boundary_flag_coefficient_bound x.1 i || i == x.1) &&
        check_polynomial_part (x.1 + 1) (x.2.1.boundary_flag_coefficient_bound x.1) x.2.1.discriminant) := by
  have hn : Computable fun x : ℕ × PolynomialLeadingData × List polynomial_part × List polynomial_part => x.1 :=
    Computable.fst
  have hs : Computable fun x : ℕ × PolynomialLeadingData × List polynomial_part × List polynomial_part => x.2.1 :=
    Computable.fst.comp Computable.snd
  refine computable_bool_and (computable_bool_and (computable_bool_and (computable_bool_and (computable_bool_and
    (computable_bool_and (computable_bool_and (computable_bool_and (computable_bool_and (computable_bool_and ?_ ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact Primrec.beq.to_comp.comp
      (Primrec.list_length.to_comp.comp (primrec_auxiliary_graph_polynomial.to_comp.comp hs)) hn
  · exact computable_list_nodup.comp (primrec_leading_data_others.to_comp.comp hs)
  · exact computable_all
      (p := fun (x : ℕ × PolynomialLeadingData × List polynomial_part × List polynomial_part) (i : ℕ) => decide (i < x.1))
      (primrec_leading_data_others.to_comp.comp hs)
      (Primrec.nat_lt.decide.to_comp.comp Computable.snd (hn.comp Computable.fst))
  · exact Primrec.nat_lt.decide.to_comp.comp (Computable.const 0)
      (primrec_degree.to_comp.comp hs)
  · exact Primrec.beq.to_comp.comp
      (Primrec.list_length.to_comp.comp (primrec_polynomial_data.to_comp.comp hs))
      (Primrec.list_length.to_comp.comp (primrec_leading_data_others.to_comp.comp hs))
  · exact computable_boundary_check h hn hs (primrec_leading_coefficient.to_comp.comp hs)
  · exact computable_polynomial_part_check h hn hs (primrec_remainder.to_comp.comp hs)
  · exact computable_all (p := fun (x : ℕ × PolynomialLeadingData × List polynomial_part × List polynomial_part)
        (t : List ℕ × ℤ) => decide (t.1.getD x.1 0 < x.2.1.degree))
      (primrec_remainder.to_comp.comp hs)
      (Primrec.nat_lt.decide.to_comp.comp ((Primrec.list_getD 0).to_comp.comp
        (Computable.fst.comp Computable.snd) (hn.comp Computable.fst))
        (primrec_degree.to_comp.comp (hs.comp Computable.fst)))
  · exact computable_boundary_check h hn hs (primrec_denominator.to_comp.comp hs)
  · exact computable_all (primrec_polynomial_data.to_comp.comp hs)
      (computable_polynomial_part_check h (hn.comp Computable.fst) (hs.comp Computable.fst)
        Computable.snd)
  · exact computable_boundary_check h hn hs (primrec_discriminant.to_comp.comp hs)

private theorem computable_discriminant_check (h : polynomial_lifting_condition_16) :
    Computable fun x : ℕ × PolynomialLeadingData × List polynomial_part × List polynomial_part =>
      (compare_polynomial_parts (x.1 + 1) (add (mul x.2.1.exists_integer_of_power_basis_exists_root.1 (x.2.1.augmented_integer_poly x.1))
          (mul x.2.1.exists_integer_of_power_basis_exists_root.2 (bounded_of_pderiv_relations x.1 (x.2.1.augmented_integer_poly x.1)))) x.2.1.discriminant &&
        compare_polynomial_parts (x.1 + 1) (mul x.2.1.leading x.2.1.intermediate_field_of_pair.1) x.2.1.delta &&
        compare_polynomial_parts (x.1 + 1) (mul x.2.1.denominator x.2.1.intermediate_field_of_pair.2.1) x.2.1.delta &&
        compare_polynomial_parts (x.1 + 1) (mul x.2.1.discriminant x.2.1.intermediate_field_of_pair.2.2.1) x.2.1.delta &&
        compare_polynomial_parts (x.1 + 1) (mul (mul (bounded_of_pderiv_relations x.1 (x.2.1.augmented_integer_poly x.1))
          (pow x.2.1.denominator x.2.1.others.length)) x.2.1.intermediate_field_of_pair.2.2.2) x.2.1.delta) := by
  have hn : Computable fun x : ℕ × PolynomialLeadingData × List polynomial_part × List polynomial_part => x.1 :=
    Computable.fst
  have hs : Computable fun x : ℕ × PolynomialLeadingData × List polynomial_part × List polynomial_part => x.2.1 :=
    Computable.fst.comp Computable.snd
  have hG := (computable_augmented_integer_poly h).comp (hn.pair hs)
  obtain ⟨log_height_add_le_of_finrank_le, -, hmul, ten_101, -, -, hpd, -, -, -, heq, -⟩ := h
  have hm := Primrec.nat_add.to_comp.comp hn (Computable.const 1)
  have h_loc_1386 := primrec_delta.to_comp.comp hs
  have hq := primrec_intermediate_field_of_pair.to_comp.comp hs
  have h_le_3399 := hpd.comp hn hG
  refine computable_bool_and (computable_bool_and (computable_bool_and (computable_bool_and ?_ ?_) ?_) ?_) ?_
  · exact (heq.comp (hm.pair ((log_height_add_le_of_finrank_le.comp
      (hmul.comp (Computable.fst.comp (primrec_power_basis_root.to_comp.comp hs)) hG)
      (hmul.comp (Computable.snd.comp (primrec_power_basis_root.to_comp.comp hs)) h_le_3399)).pair
      (primrec_discriminant.to_comp.comp hs)))).of_eq fun _ => rfl
  · exact (heq.comp (hm.pair ((hmul.comp (primrec_leading_coefficient.to_comp.comp hs)
      (Computable.fst.comp hq)).pair h_loc_1386))).of_eq fun _ => rfl
  · exact (heq.comp (hm.pair ((hmul.comp (primrec_denominator.to_comp.comp hs)
      (Computable.fst.comp (Computable.snd.comp hq))).pair h_loc_1386))).of_eq fun _ => rfl
  · exact (heq.comp (hm.pair ((hmul.comp (primrec_discriminant.to_comp.comp hs)
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hq)))).pair h_loc_1386))).of_eq
      fun _ => rfl
  · exact (heq.comp (hm.pair ((hmul.comp (hmul.comp h_le_3399
      (ten_101.comp (primrec_denominator.to_comp.comp hs)
        (Primrec.list_length.to_comp.comp (primrec_leading_data_others.to_comp.comp hs))))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hq)))).pair h_loc_1386))).of_eq
      fun _ => rfl

private theorem computable_membership_check (h : polynomial_lifting_condition_16) :
    Computable fun x : ℕ × PolynomialLeadingData × List polynomial_part × List polynomial_part =>
      (x.2.1.membership.length == x.2.2.1.length &&
        ((x.2.2.1.map (trunc x.1)).zip x.2.1.membership).all (fun y =>
          y.2.length == (x.2.1.equations x.1).length &&
            compare_polynomial_parts (x.1 + 1) (mul x.2.1.delta y.1) (weierstrass_sum_sub_coordinates (y.2.zip (x.2.1.equations x.1))))) := by
  have hn : Computable fun x : ℕ × PolynomialLeadingData × List polynomial_part × List polynomial_part => x.1 :=
    Computable.fst
  have hs : Computable fun x : ℕ × PolynomialLeadingData × List polynomial_part × List polynomial_part => x.2.1 :=
    Computable.fst.comp Computable.snd
  have hρ : Computable fun x : ℕ × PolynomialLeadingData × List polynomial_part × List polynomial_part => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have heqs := (computable_polynomial_equation h).comp (hn.pair hs)
  obtain ⟨-, -, hmul, -, -, -, -, trace_bound_of_entry_bounds, commuting_matrix_polynomial_relation, -, heq, -⟩ := h
  have h_loc_1143 : Computable₂ fun (x : ℕ × PolynomialLeadingData × List polynomial_part × List polynomial_part)
      (p : polynomial_part) => trunc x.1 p := by
    have hT := trace_bound_of_entry_bounds.comp (hn.comp Computable.fst) Computable.snd
    exact hT
  have is_unit_of_matrix_base_change := computable_list_map_1 hρ h_loc_1143
  have h_loc_20633 : Computable₂ fun (x : ℕ × PolynomialLeadingData × List polynomial_part × List polynomial_part)
      (y : polynomial_part × List polynomial_part) =>
      (y.2.length == (x.2.1.equations x.1).length &&
        compare_polynomial_parts (x.1 + 1) (mul x.2.1.delta y.1) (weierstrass_sum_sub_coordinates (y.2.zip (x.2.1.equations x.1)))) := by
    have hT := computable_bool_and (Primrec.beq.to_comp.comp
        (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.snd))
        (Primrec.list_length.to_comp.comp (heqs.comp Computable.fst)))
      (heq.comp ((Primrec.nat_add.to_comp.comp (hn.comp Computable.fst) (Computable.const 1)).pair
        ((hmul.comp (primrec_delta.to_comp.comp (hs.comp Computable.fst))
          (Computable.fst.comp Computable.snd)).pair
        (commuting_matrix_polynomial_relation.comp (primrec_list_zip.to_comp.comp (Computable.snd.comp Computable.snd)
          (heqs.comp Computable.fst))))))
    exact hT
  refine computable_bool_and ?_ ?_
  · exact (Primrec.beq.to_comp.comp
      (Primrec.list_length.to_comp.comp (primrec_membership.to_comp.comp hs))
      (Primrec.list_length.to_comp.comp hρ)).of_eq fun _ => rfl
  · exact (computable_all
      (primrec_list_zip.to_comp.comp is_unit_of_matrix_base_change (primrec_membership.to_comp.comp hs)) h_loc_20633).of_eq
      fun _ => rfl

private theorem computable_cover_check (h : polynomial_lifting_condition_16) :
    Computable fun x : ℕ × PolynomialLeadingData × List polynomial_part × List polynomial_part =>
      (x.2.1.cover.length == (x.2.1.equations x.1).length &&
        ((x.2.1.equations x.1).zip x.2.1.cover).all (fun y =>
          y.2.1.length == x.2.2.1.length && y.2.2.length == x.2.2.2.length &&
            compare_polynomial_parts x.1 (mul (pow (shift_polynomial_part x.1 x.2.1.auxiliary_graph_polynomial x.2.1.delta) x.2.1.degree_bound_6)
                    (pow (shift_polynomial_part x.1 x.2.1.auxiliary_graph_polynomial y.1) x.2.1.degree_bound_6))
              (add (weierstrass_sum_sub_coordinates (y.2.1.zip x.2.2.1)) (weierstrass_sum_sub_coordinates (y.2.2.zip x.2.2.2))))) := by
  have hn : Computable fun x : ℕ × PolynomialLeadingData × List polynomial_part × List polynomial_part => x.1 :=
    Computable.fst
  have hs : Computable fun x : ℕ × PolynomialLeadingData × List polynomial_part × List polynomial_part => x.2.1 :=
    Computable.fst.comp Computable.snd
  have hρ : Computable fun x : ℕ × PolynomialLeadingData × List polynomial_part × List polynomial_part => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have he : Computable fun x : ℕ × PolynomialLeadingData × List polynomial_part × List polynomial_part => x.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have heqs := (computable_polynomial_equation h).comp (hn.pair hs)
  obtain ⟨log_height_add_le_of_finrank_le, -, hmul, ten_101, -, -, -, -, commuting_matrix_polynomial_relation, hsub, heq, -⟩ := h
  have hx : Computable fun q : (ℕ × PolynomialLeadingData × List polynomial_part × List polynomial_part) ×
      (polynomial_part × (List polynomial_part × List polynomial_part)) => q.1 := Computable.fst
  have hy : Computable fun q : (ℕ × PolynomialLeadingData × List polynomial_part × List polynomial_part) ×
      (polynomial_part × (List polynomial_part × List polynomial_part)) => q.2 := Computable.snd
  have h_loc_8774 : ∀ {F : (ℕ × PolynomialLeadingData × List polynomial_part × List polynomial_part) ×
      (polynomial_part × (List polynomial_part × List polynomial_part)) → polynomial_part}, Computable F →
      Computable fun q => shift_polynomial_part q.1.1 q.1.2.1.auxiliary_graph_polynomial (F q) := fun hF =>
    (hsub.comp ((hn.comp hx).pair ((primrec_auxiliary_graph_polynomial.to_comp.comp (hs.comp hx)).pair hF))).of_eq
      fun _ => rfl
  have hce := primrec_degree_bound_1.to_comp.comp (hs.comp hx)
  have h_loc_20633 : Computable₂ fun (x : ℕ × PolynomialLeadingData × List polynomial_part × List polynomial_part)
      (y : polynomial_part × (List polynomial_part × List polynomial_part)) =>
      (y.2.1.length == x.2.2.1.length && y.2.2.length == x.2.2.2.length &&
        compare_polynomial_parts x.1 (mul (pow (shift_polynomial_part x.1 x.2.1.auxiliary_graph_polynomial x.2.1.delta) x.2.1.degree_bound_6)
                (pow (shift_polynomial_part x.1 x.2.1.auxiliary_graph_polynomial y.1) x.2.1.degree_bound_6))
          (add (weierstrass_sum_sub_coordinates (y.2.1.zip x.2.2.1)) (weierstrass_sum_sub_coordinates (y.2.2.zip x.2.2.2)))) := by
    have hT := computable_bool_and (computable_bool_and
      (Primrec.beq.to_comp.comp
        (Primrec.list_length.to_comp.comp (Computable.fst.comp (Computable.snd.comp hy)))
        (Primrec.list_length.to_comp.comp (hρ.comp hx)))
      (Primrec.beq.to_comp.comp
        (Primrec.list_length.to_comp.comp (Computable.snd.comp (Computable.snd.comp hy)))
        (Primrec.list_length.to_comp.comp (he.comp hx))))
      (heq.comp ((hn.comp hx).pair ((hmul.comp
          (ten_101.comp (h_loc_8774 (primrec_delta.to_comp.comp (hs.comp hx))) hce)
          (ten_101.comp (h_loc_8774 (Computable.fst.comp hy)) hce)).pair
        (log_height_add_le_of_finrank_le.comp
          (commuting_matrix_polynomial_relation.comp (primrec_list_zip.to_comp.comp (Computable.fst.comp (Computable.snd.comp hy))
            (hρ.comp hx)))
          (commuting_matrix_polynomial_relation.comp (primrec_list_zip.to_comp.comp (Computable.snd.comp (Computable.snd.comp hy))
            (he.comp hx)))))))
    exact hT
  refine computable_bool_and ?_ ?_
  · exact (Primrec.beq.to_comp.comp
      (Primrec.list_length.to_comp.comp (primrec_cover.to_comp.comp hs))
      (Primrec.list_length.to_comp.comp heqs)).of_eq fun _ => rfl
  · exact (computable_all
      (primrec_list_zip.to_comp.comp heqs (primrec_cover.to_comp.comp hs)) h_loc_20633).of_eq
      fun _ => rfl

private theorem computable_leading_data_check (h : polynomial_lifting_condition_16) :
    Computable fun x : ℕ × PolynomialLeadingData × List polynomial_part × List polynomial_part =>
      x.2.1.check x.1 x.2.2.1 x.2.2.2 := by
  have hA := computable_leading_data_conditions h
  have hB := computable_discriminant_check h
  have hC := computable_membership_check h
  have hD := computable_cover_check h
  refine (computable_bool_and (computable_bool_and (computable_bool_and hA hB) hC) hD).of_eq fun x => ?_
  simp only [PolynomialLeadingData.check, Bool.and_assoc]

private theorem computable_leading_data_size (h : polynomial_lifting_condition_16) :
    Computable fun p : ℕ × PolynomialLeadingData => p.2.size p.1 := by
  have heqs := computable_polynomial_equation h
  have hsize := h.2.2.2.2.2.2.2.2.2.2.2.2
  have hl := computable_list_sum_1 (computable_list_map_1 (g := fun (_ : ℕ × PolynomialLeadingData) (z : ℤ) =>
    z.natAbs) (primrec_auxiliary_graph_polynomial.to_comp.comp Computable.snd)
    (primrec_int_nat_abs.to_comp.comp Computable.snd))
  have hp := computable_list_sum_1 (computable_list_map_1
    (g := fun (p : ℕ × PolynomialLeadingData) (q : polynomial_part) => polynomial_part.size (p.1 + 1) q)
    (Primrec.list_cons.to_comp.comp (primrec_delta.to_comp.comp Computable.snd) heqs)
    (hsize.comp (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.fst)
      (Computable.const 1)) Computable.snd))
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp Computable.fst (Computable.const 1)) hl) hp

theorem eventual_polynomial_bound : polynomial_coefficient_condition_18 := by
  intro h
  have h_loc_20200 := computable_leading_data_check h
  have module_condition_of_valuation_and_aut := computable_leading_data_size h
  obtain ⟨log_height_add_le_of_finrank_le, -, -, -, hconst, -, -, -, commuting_matrix_polynomial_relation, hsub, heq, -⟩ := h
  refine ⟨?_, ?_⟩
  · simp only [check_polynomial_parts]
    have hn : Computable fun y : ℕ × List polynomial_part × polynomial_parameter_1 => y.1 := Computable.fst
    have hρ : Computable fun y : ℕ × List polynomial_part × polynomial_parameter_1 => y.2.1 :=
      Computable.fst.comp Computable.snd
    have hS : Computable fun y : ℕ × List polynomial_part × polynomial_parameter_1 => y.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hA : Computable fun y : ℕ × List polynomial_part × polynomial_parameter_1 => y.2.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have hB : Computable fun y : ℕ × List polynomial_part × polynomial_parameter_1 => y.2.2.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
        Computable.snd)))
    have hz : Computable fun y : ℕ × List polynomial_part × polynomial_parameter_1 => y.2.2.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
        Computable.snd)))
    have hg : Computable₂ fun (y : ℕ × List polynomial_part × polynomial_parameter_1) (s : PolynomialLeadingData) =>
        s.distinguished_polynomial_part y.1 := by
      have hT := hsub.comp ((hn.comp Computable.fst).pair
        ((primrec_auxiliary_graph_polynomial.to_comp.comp Computable.snd).pair
          (primrec_delta.to_comp.comp Computable.snd)))
      exact hT
    have h_loc_11417 := computable_list_map_1 hS hg
    have h_loc_20633 : Computable₂ fun (y : ℕ × List polynomial_part × polynomial_parameter_1) (t : ℕ) =>
        (y.2.2.1.getD t default).check y.1 y.2.1
          ((y.2.2.1.map (PolynomialLeadingData.distinguished_polynomial_part y.1)).take t) := by
      have hT := h_loc_20200.comp ((hn.comp Computable.fst).pair
        (((Primrec.list_getD default).to_comp.comp (hS.comp Computable.fst) Computable.snd).pair
          ((hρ.comp Computable.fst).pair
            (Primrec.list_take.to_comp.comp Computable.snd (h_loc_11417.comp Computable.fst)))))
      exact hT
    refine computable_bool_and (computable_bool_and (computable_bool_and (computable_bool_and ?_ ?_) ?_) ?_) ?_
    · exact (Primrec.not.to_comp.comp (Primrec.beq.to_comp.comp hz (Computable.const 0))).of_eq
        fun _ => rfl
    · exact (Primrec.beq.to_comp.comp (Primrec.list_length.to_comp.comp hA)
        (Primrec.list_length.to_comp.comp hρ)).of_eq fun _ => rfl
    · exact (Primrec.beq.to_comp.comp (Primrec.list_length.to_comp.comp hB)
        (Primrec.list_length.to_comp.comp hS)).of_eq fun _ => rfl
    · exact (heq.comp (hn.pair ((log_height_add_le_of_finrank_le.comp (commuting_matrix_polynomial_relation.comp (primrec_list_zip.to_comp.comp hA hρ))
        (commuting_matrix_polynomial_relation.comp (primrec_list_zip.to_comp.comp hB h_loc_11417))).pair (hconst.comp hz)))).of_eq
        fun _ => rfl
    · exact (computable_all (Primrec.list_range.to_comp.comp
        (Primrec.list_length.to_comp.comp hS)) h_loc_20633).of_eq fun _ => rfl
  · have hS : Computable fun y : ℕ × polynomial_parameter_1 => y.2.1 := Computable.fst.comp Computable.snd
    have hg : Computable₂ fun (y : ℕ × polynomial_parameter_1) (s : PolynomialLeadingData) => s.size y.1 := by
      have hp : Computable fun p : (ℕ × polynomial_parameter_1) × PolynomialLeadingData => (p.1.1, p.2) :=
        (Computable.fst.comp Computable.fst).pair Computable.snd
      have hT := module_condition_of_valuation_and_aut.comp hp
      exact hT
    have hsum := computable_list_sum_1 (computable_list_map_1 hS hg)
    exact (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hsum Computable.fst)
      (Computable.const 1)).of_eq fun y => rfl

end w_arith.AbelianHeights_1
