#!/bin/bash
# final.sh LISTDIR NAME [SIZE] [PLACES OF A CLOSING TABLE] : the cut of a list (rows.bin, certificate.txt) into files and closing tables. Results in cut/final_NAME/: file.bin (u32 for each line R or V of the certificate: number of its file), J.txt (first label of each closing table from the second on, host * 16^14 + sum of (power a + 6) * 16^a, the order of the library); close/N.lab (labels with a closing row of file N), J.txt.files (files with rows in each closing table), logs
export QED_WORK="${QED_WORK:-$PWD}"; D=$1; N=$2; MX=${3:-930000}; CT=${4:-300000}; cd "$QED_WORK"/plans/v/kernel/k2/cut; O=final_$N; mkdir -p $O r$N r$N.w; off="$QED_WORK"/bin/off; export OFF_MEM=14G
$off ./rows2e $D/rows.bin $D/certificate.txt r$N t > $O/conv.log 2>&1 || { echo "conv" > $O/stop; exit 1; }
$off ./low r$N >> $O/conv.log 2>&1
$off ./part9 r$N $MX 1 $O/a.blk 1 8 10 > $O/part.log 2>&1
$off ./fix r$N $O/a.blk $O/cut.blk 131071 900000 8000 > $O/fix.log 2>&1 || { echo "fix" > $O/stop; exit 1; }
mkdir -p $O/close; CLOSE=$O/close CUTS=$O/J.txt $off ./tables3 r$N $O/cut.blk $CT > $O/tables.log 2>&1
python3 order.py $D/certificate.txt $O/cut.blk $O/file.bin > $O/order.log 2>&1
# every tenth file with the vanishing labels
OFF_MEM=8G $off python3 van.py 1 $D/certificate.txt $O/cut.blk $O/v 10 3 > $O/van1.log 2>&1
cd ../gen; for p in 0 1; do OFF_MEM=8G $off python3 ../cut/edges2.py ../cut/$O/v.e $p 2 ../cut/$O/v.part.txt > ../cut/$O/v.$p.log 2>&1 & done; wait; cd ../cut
OFF_MEM=8G $off python3 van.py 2 $D/certificate.txt $O/cut.blk $O/v 10 3 > $O/van2.log 2>&1
echo end > $O/end
