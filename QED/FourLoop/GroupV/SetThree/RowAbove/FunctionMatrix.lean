/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegCore
meta import QED.FourLoop.GroupV.Rows.MatrixText

/-!
# The functions of the row for `t > 1`: numbers

The 142 functions `H j` of this row are combinations `H j = ∑ i, S j i * G i` of the 358 functions
`G i` of the path (`pathFunctionList`), with polynomials `S j i` in `t` over the rational numbers.
The text contains one word for each `j`. Its entries `i/d:p` say that `S j i` is the polynomial with
the coefficients `p`, the lowest power first, divided by `d` (`stored_matrix`, in
`QED.FourLoop.GroupV.Rows.MatrixText`). In 128 rows there is only one entry.

`functionMatrix` is the list of the rows; `storedMatrix 142 358 functionMatrix` is the matrix `S`
(`QED.FourLoop.GroupV.Rows.StoredMatrix`). `isChange` proves that the system of the row follows from
the equations along the path by this change of functions.
-/

@[expose] public section

set_option linter.style.longLine false

namespace QED.FourLoop.GroupV.SetThree.RowAbove

stored_matrix functionMatrix columns 358 "99/1:1
112/1:1
142/1:1
146/1:1
148/1:1;290/152:1401
149/1:1;290/152:-467
150/1:1;290/304:1401
151/1:1;290/76:9155
153/1:1;290/152:-5325
172/1:1
173/1:1
174/1:1
176/1:1;290/152:7613
180/1:1;290/152:5325
181/1:1;290/152:5173
184/1:1
188/1:1;290/19:543
195/1:1
196/1:1
197/1:1
198/1:1
199/1:1
201/1:1
202/1:1
203/1:1
204/1:1
205/1:1
209/1:1
217/1:1
219/1:1
220/1:1
222/1:1
223/1:1
225/1:1
227/1:1
228/1:1
229/1:1
230/1:1
231/1:1
232/1:1
235/1:1
238/1:1
239/1:1
240/1:1
241/1:1
247/1:1
248/1:1
249/1:1
250/1:1
251/1:1
252/1:1
254/1:1
255/1:1
256/1:1
257/1:1
258/1:1
259/1:1
263/1:1
264/1:1
270/1:1
271/1:1
271/1:1;272/1:1
271/2:1;273/1:1
275/1:1
276/1:1
277/1:1
278/1:1
279/1:1
280/1:1
281/1:1
282/1:1
283/1:1
284/1:1
288/1:1
290/1:1
290/2090:2143;291/1:1
290/76:241;292/1:1
290/38:55;293/1:1
294/1:1
295/1:1
296/1:1
297/1:1
298/1:1
299/1:1
300/1:1
301/1:1
302/1:1
303/1:1
304/1:1
305/1:1
306/1:1
307/1:1
308/1:1
309/1:1
310/1:1
311/1:1
312/1:1
313/1:1
314/1:1
315/1:1
316/1:1
317/1:1
318/1:1
319/1:1
320/1:1
321/1:1
322/1:1
323/1:1
324/1:1
325/1:1
326/1:1
327/1:1
328/1:1
329/1:1
330/1:1
331/1:1
332/1:1
333/1:1
334/1:1
335/1:1
336/1:1
337/1:1
338/1:1
339/1:1
340/1:1
341/1:1
342/1:1
343/1:1
344/1:1
345/1:1
346/1:1
347/1:1
348/1:1
349/1:1
350/1:1
351/1:1
352/1:1
353/1:1
354/1:1
355/1:1
356/1:1
357/1:1"

end QED.FourLoop.GroupV.SetThree.RowAbove
