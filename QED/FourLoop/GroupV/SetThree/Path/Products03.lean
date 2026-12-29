/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Columns
public import QED.FourLoop.GroupV.SetThree.Path.ProductRows
public import QED.FourLoop.GroupV.SetThree.Path.RowFactors
public import QED.FourLoop.GroupV.SetThree.Path.Limits02
public import QED.FourLoop.GroupV.SetThree.Path.Limits03

/-!
# Products of the rows of the path of set 3 with the change of columns: the rows 127 to 236

The kernel checks for each row that its products with the 438 new columns have the limits of the
table `Limits`, by the test of `RowProducts`. The numbers in a theorem are the bits of a digit, the
number of powers of `z` for which there is room, and the largest power of `d - 4` in the
denominators of the columns.
-/

-- one theorem after the other: together they would need more than 14 GB
set_option Elab.async false

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.Path.Products

open QED.Algebra.RatCert.Replay RowFactors Columns

theorem products127 :
    checkProducts factors groups 432 90 4 ProductRows.row127 Limits.row127 = true := by
  decide +kernel

theorem products128 :
    checkProducts factors groups 432 90 4 ProductRows.row128 Limits.row128 = true := by
  decide +kernel

theorem products129 :
    checkProducts factors groups 432 89 4 ProductRows.row129 Limits.row129 = true := by
  decide +kernel

theorem products130 :
    checkProducts factors groups 432 92 4 ProductRows.row130 Limits.row130 = true := by
  decide +kernel

theorem products131 :
    checkProducts factors groups 432 92 4 ProductRows.row131 Limits.row131 = true := by
  decide +kernel

theorem products132 :
    checkProducts factors groups 432 85 4 ProductRows.row132 Limits.row132 = true := by
  decide +kernel

theorem products133 :
    checkProducts factors groups 432 88 4 ProductRows.row133 Limits.row133 = true := by
  decide +kernel

theorem products134 :
    checkProducts factors groups 432 82 4 ProductRows.row134 Limits.row134 = true := by
  decide +kernel

theorem products135 :
    checkProducts factors groups 432 90 4 ProductRows.row135 Limits.row135 = true := by
  decide +kernel

theorem products136 :
    checkProducts factors groups 432 90 4 ProductRows.row136 Limits.row136 = true := by
  decide +kernel

theorem products137 :
    checkProducts factors groups 432 82 4 ProductRows.row137 Limits.row137 = true := by
  decide +kernel

theorem products138 :
    checkProducts factors groups 432 82 4 ProductRows.row138 Limits.row138 = true := by
  decide +kernel

theorem products139 :
    checkProducts factors groups 432 82 4 ProductRows.row139 Limits.row139 = true := by
  decide +kernel

theorem products140 :
    checkProducts factors groups 432 98 4 ProductRows.row140 Limits.row140 = true := by
  decide +kernel

theorem products141 :
    checkProducts factors groups 432 97 4 ProductRows.row141 Limits.row141 = true := by
  decide +kernel

theorem products142 :
    checkProducts factors groups 432 86 4 ProductRows.row142 Limits.row142 = true := by
  decide +kernel

theorem products143 :
    checkProducts factors groups 432 86 4 ProductRows.row143 Limits.row143 = true := by
  decide +kernel

theorem products144 :
    checkProducts factors groups 432 82 4 ProductRows.row144 Limits.row144 = true := by
  decide +kernel

theorem products145 :
    checkProducts factors groups 432 82 4 ProductRows.row145 Limits.row145 = true := by
  decide +kernel

theorem products146 :
    checkProducts factors groups 432 88 4 ProductRows.row146 Limits.row146 = true := by
  decide +kernel

theorem products147 :
    checkProducts factors groups 432 87 4 ProductRows.row147 Limits.row147 = true := by
  decide +kernel

theorem products148 :
    checkProducts factors groups 432 89 4 ProductRows.row148 Limits.row148 = true := by
  decide +kernel

theorem products149 :
    checkProducts factors groups 432 90 4 ProductRows.row149 Limits.row149 = true := by
  decide +kernel

theorem products150 :
    checkProducts factors groups 432 90 4 ProductRows.row150 Limits.row150 = true := by
  decide +kernel

theorem products151 :
    checkProducts factors groups 432 91 4 ProductRows.row151 Limits.row151 = true := by
  decide +kernel

theorem products152 :
    checkProducts factors groups 432 90 4 ProductRows.row152 Limits.row152 = true := by
  decide +kernel

theorem products153 :
    checkProducts factors groups 432 90 4 ProductRows.row153 Limits.row153 = true := by
  decide +kernel

theorem products154 :
    checkProducts factors groups 432 100 4 ProductRows.row154 Limits.row154 = true := by
  decide +kernel

theorem products155 :
    checkProducts factors groups 432 91 4 ProductRows.row155 Limits.row155 = true := by
  decide +kernel

theorem products156 :
    checkProducts factors groups 432 95 4 ProductRows.row156 Limits.row156 = true := by
  decide +kernel

theorem products157 :
    checkProducts factors groups 432 92 4 ProductRows.row157 Limits.row157 = true := by
  decide +kernel

theorem products158 :
    checkProducts factors groups 432 93 4 ProductRows.row158 Limits.row158 = true := by
  decide +kernel

theorem products159 :
    checkProducts factors groups 432 82 4 ProductRows.row159 Limits.row159 = true := by
  decide +kernel

theorem products160 :
    checkProducts factors groups 432 89 4 ProductRows.row160 Limits.row160 = true := by
  decide +kernel

theorem products161 :
    checkProducts factors groups 432 90 4 ProductRows.row161 Limits.row161 = true := by
  decide +kernel

theorem products162 :
    checkProducts factors groups 432 92 4 ProductRows.row162 Limits.row162 = true := by
  decide +kernel

theorem products163 :
    checkProducts factors groups 432 94 4 ProductRows.row163 Limits.row163 = true := by
  decide +kernel

theorem products164 :
    checkProducts factors groups 432 95 4 ProductRows.row164 Limits.row164 = true := by
  decide +kernel

theorem products165 :
    checkProducts factors groups 432 82 4 ProductRows.row165 Limits.row165 = true := by
  decide +kernel

theorem products166 :
    checkProducts factors groups 432 82 4 ProductRows.row166 Limits.row166 = true := by
  decide +kernel

theorem products167 :
    checkProducts factors groups 432 90 4 ProductRows.row167 Limits.row167 = true := by
  decide +kernel

theorem products168 :
    checkProducts factors groups 432 90 4 ProductRows.row168 Limits.row168 = true := by
  decide +kernel

theorem products169 :
    checkProducts factors groups 432 100 4 ProductRows.row169 Limits.row169 = true := by
  decide +kernel

theorem products170 :
    checkProducts factors groups 432 102 4 ProductRows.row170 Limits.row170 = true := by
  decide +kernel

theorem products171 :
    checkProducts factors groups 432 100 4 ProductRows.row171 Limits.row171 = true := by
  decide +kernel

theorem products172 :
    checkProducts factors groups 432 88 4 ProductRows.row172 Limits.row172 = true := by
  decide +kernel

theorem products173 :
    checkProducts factors groups 432 90 4 ProductRows.row173 Limits.row173 = true := by
  decide +kernel

theorem products174 :
    checkProducts factors groups 432 92 4 ProductRows.row174 Limits.row174 = true := by
  decide +kernel

theorem products175 :
    checkProducts factors groups 432 87 4 ProductRows.row175 Limits.row175 = true := by
  decide +kernel

theorem products176 :
    checkProducts factors groups 432 92 4 ProductRows.row176 Limits.row176 = true := by
  decide +kernel

theorem products177 :
    checkProducts factors groups 432 90 4 ProductRows.row177 Limits.row177 = true := by
  decide +kernel

theorem products178 :
    checkProducts factors groups 432 90 4 ProductRows.row178 Limits.row178 = true := by
  decide +kernel

theorem products179 :
    checkProducts factors groups 432 89 4 ProductRows.row179 Limits.row179 = true := by
  decide +kernel

theorem products180 :
    checkProducts factors groups 432 90 4 ProductRows.row180 Limits.row180 = true := by
  decide +kernel

theorem products181 :
    checkProducts factors groups 432 90 4 ProductRows.row181 Limits.row181 = true := by
  decide +kernel

theorem products182 :
    checkProducts factors groups 432 91 4 ProductRows.row182 Limits.row182 = true := by
  decide +kernel

theorem products183 :
    checkProducts factors groups 432 90 4 ProductRows.row183 Limits.row183 = true := by
  decide +kernel

theorem products184 :
    checkProducts factors groups 432 92 4 ProductRows.row184 Limits.row184 = true := by
  decide +kernel

theorem products185 :
    checkProducts factors groups 432 82 4 ProductRows.row185 Limits.row185 = true := by
  decide +kernel

theorem products186 :
    checkProducts factors groups 432 82 4 ProductRows.row186 Limits.row186 = true := by
  decide +kernel

theorem products187 :
    checkProducts factors groups 432 82 4 ProductRows.row187 Limits.row187 = true := by
  decide +kernel

theorem products188 :
    checkProducts factors groups 432 82 4 ProductRows.row188 Limits.row188 = true := by
  decide +kernel

theorem products189 :
    checkProducts factors groups 432 82 4 ProductRows.row189 Limits.row189 = true := by
  decide +kernel

theorem products190 :
    checkProducts factors groups 432 98 4 ProductRows.row190 Limits.row190 = true := by
  decide +kernel

theorem products191 :
    checkProducts factors groups 432 95 4 ProductRows.row191 Limits.row191 = true := by
  decide +kernel

theorem products192 :
    checkProducts factors groups 432 98 4 ProductRows.row192 Limits.row192 = true := by
  decide +kernel

theorem products193 :
    checkProducts factors groups 432 95 4 ProductRows.row193 Limits.row193 = true := by
  decide +kernel

theorem products194 :
    checkProducts factors groups 432 93 4 ProductRows.row194 Limits.row194 = true := by
  decide +kernel

theorem products195 :
    checkProducts factors groups 432 97 4 ProductRows.row195 Limits.row195 = true := by
  decide +kernel

theorem products196 :
    checkProducts factors groups 432 97 4 ProductRows.row196 Limits.row196 = true := by
  decide +kernel

theorem products197 :
    checkProducts factors groups 432 98 4 ProductRows.row197 Limits.row197 = true := by
  decide +kernel

theorem products198 :
    checkProducts factors groups 432 90 4 ProductRows.row198 Limits.row198 = true := by
  decide +kernel

theorem products199 :
    checkProducts factors groups 432 90 4 ProductRows.row199 Limits.row199 = true := by
  decide +kernel

theorem products200 :
    checkProducts factors groups 432 91 4 ProductRows.row200 Limits.row200 = true := by
  decide +kernel

theorem products201 :
    checkProducts factors groups 432 93 4 ProductRows.row201 Limits.row201 = true := by
  decide +kernel

theorem products202 :
    checkProducts factors groups 432 95 4 ProductRows.row202 Limits.row202 = true := by
  decide +kernel

theorem products203 :
    checkProducts factors groups 432 95 4 ProductRows.row203 Limits.row203 = true := by
  decide +kernel

theorem products204 :
    checkProducts factors groups 432 88 4 ProductRows.row204 Limits.row204 = true := by
  decide +kernel

theorem products205 :
    checkProducts factors groups 432 95 4 ProductRows.row205 Limits.row205 = true := by
  decide +kernel

theorem products206 :
    checkProducts factors groups 432 92 4 ProductRows.row206 Limits.row206 = true := by
  decide +kernel

theorem products207 :
    checkProducts factors groups 432 84 4 ProductRows.row207 Limits.row207 = true := by
  decide +kernel

theorem products208 :
    checkProducts factors groups 432 86 4 ProductRows.row208 Limits.row208 = true := by
  decide +kernel

theorem products209 :
    checkProducts factors groups 432 86 4 ProductRows.row209 Limits.row209 = true := by
  decide +kernel

theorem products210 :
    checkProducts factors groups 432 89 4 ProductRows.row210 Limits.row210 = true := by
  decide +kernel

theorem products211 :
    checkProducts factors groups 432 88 4 ProductRows.row211 Limits.row211 = true := by
  decide +kernel

theorem products212 :
    checkProducts factors groups 432 82 4 ProductRows.row212 Limits.row212 = true := by
  decide +kernel

theorem products213 :
    checkProducts factors groups 432 89 4 ProductRows.row213 Limits.row213 = true := by
  decide +kernel

theorem products214 :
    checkProducts factors groups 432 89 4 ProductRows.row214 Limits.row214 = true := by
  decide +kernel

theorem products215 :
    checkProducts factors groups 432 90 4 ProductRows.row215 Limits.row215 = true := by
  decide +kernel

theorem products216 :
    checkProducts factors groups 432 87 4 ProductRows.row216 Limits.row216 = true := by
  decide +kernel

theorem products217 :
    checkProducts factors groups 432 88 4 ProductRows.row217 Limits.row217 = true := by
  decide +kernel

theorem products218 :
    checkProducts factors groups 432 86 4 ProductRows.row218 Limits.row218 = true := by
  decide +kernel

theorem products219 :
    checkProducts factors groups 432 86 4 ProductRows.row219 Limits.row219 = true := by
  decide +kernel

theorem products220 :
    checkProducts factors groups 432 89 4 ProductRows.row220 Limits.row220 = true := by
  decide +kernel

theorem products221 :
    checkProducts factors groups 432 88 4 ProductRows.row221 Limits.row221 = true := by
  decide +kernel

theorem products222 :
    checkProducts factors groups 432 89 4 ProductRows.row222 Limits.row222 = true := by
  decide +kernel

theorem products223 :
    checkProducts factors groups 432 88 4 ProductRows.row223 Limits.row223 = true := by
  decide +kernel

theorem products224 :
    checkProducts factors groups 432 89 4 ProductRows.row224 Limits.row224 = true := by
  decide +kernel

theorem products225 :
    checkProducts factors groups 432 88 4 ProductRows.row225 Limits.row225 = true := by
  decide +kernel

theorem products226 :
    checkProducts factors groups 432 86 4 ProductRows.row226 Limits.row226 = true := by
  decide +kernel

theorem products227 :
    checkProducts factors groups 432 86 4 ProductRows.row227 Limits.row227 = true := by
  decide +kernel

theorem products228 :
    checkProducts factors groups 432 88 4 ProductRows.row228 Limits.row228 = true := by
  decide +kernel

theorem products229 :
    checkProducts factors groups 432 82 4 ProductRows.row229 Limits.row229 = true := by
  decide +kernel

theorem products230 :
    checkProducts factors groups 432 88 4 ProductRows.row230 Limits.row230 = true := by
  decide +kernel

theorem products231 :
    checkProducts factors groups 432 91 4 ProductRows.row231 Limits.row231 = true := by
  decide +kernel

theorem products232 :
    checkProducts factors groups 432 100 4 ProductRows.row232 Limits.row232 = true := by
  decide +kernel

theorem products233 :
    checkProducts factors groups 432 83 4 ProductRows.row233 Limits.row233 = true := by
  decide +kernel

theorem products234 :
    checkProducts factors groups 432 89 4 ProductRows.row234 Limits.row234 = true := by
  decide +kernel

theorem products235 :
    checkProducts factors groups 432 89 4 ProductRows.row235 Limits.row235 = true := by
  decide +kernel

theorem products236 :
    checkProducts factors groups 432 89 4 ProductRows.row236 Limits.row236 = true := by
  decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Products

end
